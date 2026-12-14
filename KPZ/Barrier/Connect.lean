module

public import KPZ.Barrier.Slab

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields

variable {n i j k m : ℕ} {ω : Sample n} {Z : Zone} {x y z : ℤ} {a b : ℝ}

def Connect (Z : Zone) (ω : Sample n) (i j : ℕ) (x y : ℤ) (a : ℝ) :=
  ∃ P, Walk Z ω i j P ∧ P.site i = x ∧ P.site j = y ∧ charge P i j ≤ a

def Local (Z : Zone) (ω : Sample n) :=
  ∀ i : Fin n, ∀ x ∈ Z.domain, (depth (ω i Z.domain) x : ℝ) ≤ Z.radius

theorem Connect.mono (h : Connect Z ω i j x y a) (hab : a ≤ b) :
    Connect Z ω i j x y b := by
  obtain ⟨P,hp,hx,hy,hc⟩ := h
  exact ⟨P,hp,hx,hy,hc.trans hab⟩

theorem Connect.append (h : Connect Z ω i j x y a) (h' : Connect Z ω j k y z b)
    (hij : i ≤ j) (hjk : j ≤ k) : Connect Z ω i k x z (a+b) := by
  obtain ⟨P,hp,rfl,rfl,hc⟩ := h
  obtain ⟨Q,hq,he,rfl,hc'⟩ := h'
  refine ⟨glue P Q j,hp.glue hq he.symm,site_left _ _ hij,site_right he.symm hjk,?_⟩
  unfold charge at *
  rw [cost_left _ _ hij,cost_right _ _ hjk]
  linarith

theorem connect_step (hi : i < n) (hx : x ∈ Z.domain) (hy : y ∈ Z.domain)
    (hd : dist x y ≤ Z.radius) (h : Leg (ω ⟨i,hi⟩ (Z.cells x)) x y m) :
    Connect Z ω i (i+1) x y (speed-m) := by
  let P : Track := ⟨fun j => if j ≤ i then x else y, fun j => if j ≤ i then 0 else speed-m⟩
  have he : P.site i = x := by simp [P]
  have he' : P.site (i+1) = y := by simp [P]
  have hc : P.cost (i+1) - P.cost i = speed-m := by simp [P]
  refine ⟨P,⟨?_,?_⟩,he,he',hc.le⟩
  · intro k h₁ h₂
    rcases show k = i ∨ k = i+1 by omega with rfl|rfl
    · rwa [he]
    · rwa [he']
  intro k h₁ h₂
  obtain rfl : k = i := by omega
  unfold Step
  rw [he,he']
  exact ⟨hd,hi,m,h,hc⟩

theorem window_dist {x y : ℤ} {k : ℕ} (h : y ∈ window x k) : dist x y ≤ k := by
  rw [mem_window,← Nat.cast_le (α := ℝ),cast_abs_int,Int.cast_sub] at h
  exact h

theorem local_step (hc : Coherent ω) (hd : Local Z ω) (hi : i < n) (hx : x ∈ Z.domain)
    {p : List Move} (hp : Path (ω ⟨i,hi⟩ Z.domain) x p) (hy : endpoint x p ∈ Z.domain) :
    Connect Z ω i (i+1) x (endpoint x p) (speed-score p) := by
  have hh := (Nat.cast_le.mpr hp.le_depth).trans (hd _ x hx)
  have he : dist x (endpoint x p) ≤ p.length := window_dist (mem_window.mpr
    ((Nat.le_add_right _ _).trans (decision_bound _ _)))
  apply connect_step hi hx hy (he.trans hh)
  have hl := hp.localize (B := band x Z.radius) fun y h => mem_band.mpr ((window_dist h).trans hh)
  rw [← view_inter (hc _)] at hl
  exact ⟨p,hl,rfl,le_rfl⟩

theorem connect_of_path (hc : Coherent ω) (hd : Local Z ω)
    (hij : i ≤ j) (hj : j ≤ n) {p : List Move}
    (hp : Path (slab i j ω Z.domain) x p) (hy : endpoint x p ∈ Z.domain) :
    Connect Z ω i j x (endpoint x p) (speed*span i j - score p) := by
  induction j,hij using Nat.le_induction generalizing p with
  | base =>
    rw [slab_zero] at hp
    cases hp
    exact ⟨stay x,stay_walk hy hj,rfl,rfl,by simp [stay,charge,span,score]⟩
  | succ j hij ih =>
    rw [slab_succ hij hj] at hp
    obtain ⟨p,q,rfl,hp,hq⟩ := hp.split
    rw [endpoint_append] at hy ⊢
    have hz := start_site (fun _ h => in_view (hc _) h) hq hy
    have h₁ := ih (by omega) hp hz
    have h₂ := local_step (hc := hc) hd hj hz hq hy
    apply (h₁.append h₂ hij (Nat.le_succ _)).mono
    rw [score_append]
    unfold span
    push_cast
    linarith

theorem connect_of_leg (hc : Coherent ω) (hd : Local Z ω)
    (hij : i ≤ j) (hj : j ≤ n) (hy : y ∈ Z.domain)
    (h : Leg (slab i j ω Z.domain) x y m) :
    Connect Z ω i j x y (speed*span i j - m) := by
  obtain ⟨p,hp,rfl,hm⟩ := h
  exact (connect_of_path hc hd hij hj hp hy).mono
    (sub_le_sub_left (Nat.cast_le.mpr hm) _)

end
end KPZ.Barrier
