module

public import KPZ.Local.Box

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

/-- The sites and their defining inputs all belong to U throughout an interval. -/
def Controls (U : Set Point) (r : Route) (j : ℤ) (n : ℕ) : Prop :=
  ∀ i : ℤ, j ≤ i → i ≤ j+n →
    Uses U (fun ω => r.site ω i) ∧ ∀ ω, (i,r.site ω i) ∈ U

variable {Λ n m : ℕ} {U : Set Point} {r t : Route} {j i : ℤ} {f g : Frame} {a b : Point}

theorem Controls.short (h : Controls U r j n) (hi : j ≤ i) (hm : i+m ≤ j+n) :
    Controls U r i m := fun x hx hx' => h x (by omega) (by omega)

theorem Controls.low (h : Controls U r j n) (k : Controls U t j n) :
    Controls U (r.low t) j n := by
  intro x hx hx'
  obtain ⟨hr,hu⟩ := h x hx hx'
  obtain ⟨ht,hv⟩ := k x hx hx'
  refine ⟨fun ω η he => congrArg₂ min (hr ω η he) (ht ω η he),fun ω => ?_⟩
  rcases le_total (r.site ω x) (t.site ω x) with h|h
  · simpa only [Route.low,min_eq_left h] using hu ω
  · simpa only [Route.low,min_eq_right h] using hv ω

theorem Controls.charge (h : Controls U r j n) (Λ : ℕ) : Uses U (r.charge Λ j n) := by
  intro ω η he
  unfold Route.charge travel
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.mp hk
  have h₀ := h (j+k) (by omega) (by omega)
  have h₁ := h (j+k+1) (by omega) (by omega)
  have hc := (he _ (h₀.2 ω)).1
  simp only [stepCost,cost,pay,← h₀.1 ω η he,← h₁.1 ω η he,hc]

theorem controlled (r : Rule g)
    (ht : g.time ≤ f.layers) (hx : g.space ≤ 2*f.drift) (hr : g.radius ≤ f.drift)
    (hs : |g.slope| ≤ f.slope) (hw : f.slope*f.layers = f.drift)
    (hd : 0 < f.drift) (hb : b ∈ box f a 1) :
    Controls (box f a 30) (r.atPoint b) (a.1-4*f.layers) (8*f.layers) := by
  intro i hi hi'
  obtain ⟨h₁,h₂⟩ := box_one hb
  have hsd : (0:ℝ) < f.drift := by exact_mod_cast hd
  have hy : |(i:ℝ)-b.1| ≤ 5*f.layers := by
    rw [← Int.cast_sub,← Int.cast_abs]
    exact_mod_cast (show |i-b.1| ≤ 5*(f.layers:ℤ) by rw [abs_le] at *; omega)
  have hl : |g.line b i - a.2| ≤ 6*(f.drift:ℝ) := by
    have hh : |(b.2:ℝ)-a.2| ≤ f.drift := by rw [← Int.cast_sub,← Int.cast_abs]; exact_mod_cast h₂
    rw [Frame.line,add_sub_assoc]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hu := mul_le_mul hs hy (abs_nonneg _) ((abs_nonneg _).trans hs)
    linarith
  have hit {p : Point} (h₃ : |(p.1:ℝ)-i| ≤ 10*f.layers)
      (h₄ : |(p.2:ℝ)-g.line b i| ≤ 20*f.drift) : p ∈ box f a 30 := by
    have h₅ : |p.1-i| ≤ 10*(f.layers:ℤ) := by
      rw [← Int.cast_sub,← Int.cast_abs] at h₃
      exact_mod_cast h₃
    have h₆ : |(p.2:ℝ)-a.2| ≤ 30*f.drift :=
      (abs_sub_le _ (g.line b i) _).trans (by linarith)
    rw [← Int.cast_sub,← Int.cast_abs] at h₆
    exact ⟨by rw [abs_le] at h₅ ⊢; norm_num; omega,by exact_mod_cast h₆⟩
  constructor
  · intro ω η he
    exact (r.atPoint_local _ ω η i fun p hp _ =>
      he p (hit (hp.1.trans (by linarith)) (hp.2.trans (by linarith)))).1
  · intro ω
    apply hit
    · simp
    · exact (r.atPoint_tracks b ω i).trans (by linarith)

theorem scale_controls (h : Scale f n m) (r : Rule f) (hb : b ∈ box f a 1) :
    Controls (box f a 30) (r.atPoint b) (a.1-4*f.layers) (8*f.layers) :=
  controlled r h.time h.space h.radius (abs_of_nonneg h.speed).le h.winds h.drift hb

theorem scale_controls_flip (h : Scale f n m) (r : Rule f.flip) (hb : b ∈ box f a 1) :
    Controls (box f a 30) (r.atPoint b) (a.1-4*f.layers) (8*f.layers) :=
  controlled r h.time h.space h.radius (by simp [Frame.flip,abs_of_nonneg h.speed])
    h.winds h.drift hb

end
end KPZ.Local
