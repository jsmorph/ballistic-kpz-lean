module

public import KPZ.Local.Control

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

variable {Λ n m k l u : ℕ} {U : Set Point} {r t : Route} {j i : ℤ} {f : Frame} {a b : Point}
  {β γ δ : ℝ}

theorem charge_regular (r : Route) (Λ : ℕ) (j : ℤ) (n : ℕ) :
    Regular Λ (r.charge Λ j n) :=
  ⟨(r.charge_regular _ _ _).1,(r.charge_regular _ _ _).2⟩

theorem mark_regular (r : Route) (Λ : ℕ) (j : ℤ) : Regular Λ (r.mark Λ j) :=
  ⟨(r.mark_regular _ _).1,(r.mark_regular _ _).2⟩

theorem small_defect (hΛ : 0 < Λ) (h : r.budget Λ j n ≤ β) :
    Small Λ (r.defect Λ j n) β := by
  obtain ⟨hm,hi⟩ := r.defect_regular Λ j n
  refine ⟨⟨hm,hi⟩,?_⟩
  apply le_trans _ h
  apply le_of_eq
  exact integral_congr_ae ((r.defect_nonneg hΛ j n).mono fun _ hh => abs_of_nonneg hh)

theorem budget_short (hΛ : 0 < Λ) (r : Rule f) (a : Point) (j : ℤ)
    (h : n ≤ k*f.layers) :
    (r.atPoint a).budget Λ j n ≤ k*r.mean Λ := by
  rw [Route.budget,integral_congr_ae (r.atPoint_defect _ _ _ _),
    integral_preserving (shift_law Λ a) (r.defect_regular _ _ _).1]
  exact r.integral_short_defect hΛ _ h

theorem signed_comparison (hΛ : 0 < Λ) (hr : Controls U r j n) (ht : Controls U t j n)
    (hk : k ≤ n) (hi : j ≤ i) (hl : i+l = j+n)
    (h₀ : ∀ ω, r.site ω j ≤ t.site ω j) (h₁ : ∀ ω, t.site ω (j+n) ≤ r.site ω (j+n))
    (hp : r.budget Λ j k ≤ β) (hq : t.budget Λ i l ≤ γ)
    (hm : (r.low t).budget Λ j n ≤ δ) :
    Approx Λ U (r.mark Λ (j+k)-t.mark Λ i) (β+γ+δ) := by
  let Q := r.charge Λ j k + t.charge Λ i l - (r.low t).charge Λ j n
  have hQ : Regular Λ Q := ((charge_regular _ _ _ _).add (charge_regular _ _ _ _)).sub
    (charge_regular _ _ _ _)
  have hU : Uses U Q := by
    intro ω η he
    have h₃ := (hr.short (m := k) le_rfl (by omega)).charge Λ ω η he
    have h₄ := (ht.short hi hl.le).charge Λ ω η he
    have h₅ := (hr.low ht).charge Λ ω η he
    simp only [Q,Pi.add_apply,Pi.sub_apply,h₃,h₄,h₅]
  refine ⟨Q,hQ,hU,?_⟩
  apply (((small_defect hΛ hp).add (small_defect hΛ hq)).sub (small_defect hΛ hm)).neg.congr
  intro ω
  simp only [Q,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Route.defect,Route.mark,hl,
    Route.low,min_eq_left (h₀ ω),min_eq_right (h₁ ω)]
  ring

theorem transverse_order (h : Scale f n m) (hb : b ∈ box f a 1)
    (r : Rule f) (t : Rule f.flip) (ω : Inputs) :
    let j := a.1-4*(f.layers:ℤ)
    let k := j+↑(8*f.layers)
    (r.atPoint a).site ω j ≤ (t.atPoint b).site ω j ∧
      (t.atPoint b).site ω k ≤ (r.atPoint a).site ω k := by
  let j := a.1-4*(f.layers:ℤ)
  let k := j+↑(8*f.layers)
  have hj : (j:ℝ) = (a.1:ℝ)-4*f.layers := by simp [j]
  have hk : (k:ℝ) = (a.1:ℝ)+4*f.layers := by unfold k; push_cast; rw [hj]; ring
  have h₁ := (abs_le.mp (r.atPoint_tracks a ω j)).2
  have h₂ := (abs_le.mp (t.atPoint_tracks b ω j)).1
  have h₃ := (abs_le.mp (r.atPoint_tracks a ω k)).1
  have h₄ := (abs_le.mp (t.atPoint_tracks b ω k)).2
  have h₅ : |(b.1:ℝ)-a.1| ≤ f.layers := by
    rw [← Int.cast_sub,← Int.cast_abs]
    exact_mod_cast (box_one hb).1
  have h₆ : |(b.2:ℝ)-a.2| ≤ f.drift := by
    rw [← Int.cast_sub,← Int.cast_abs]
    exact_mod_cast (box_one hb).2
  have h₇ := mul_le_mul_of_nonneg_left (abs_le.mp h₅).1 h.speed
  have h₈ := mul_le_mul_of_nonneg_left (abs_le.mp h₅).2 h.speed
  have h₉ := (abs_nonneg _).trans h₆
  simp only [Frame.line,Frame.flip,hj,hk] at h₁ h₂ h₃ h₄
  constructor <;> apply (Int.cast_le (R := ℝ)).mp <;>
    linarith! only [h₁,h₂,h₃,h₄,(abs_le.mp h₆).1,(abs_le.mp h₆).2,h₇,h₈,h₉,h.winds,h.radius]

def mark (Λ : ℕ) (r : Rule f) (a : Point) := (r.atPoint a).mark Λ a.1

theorem transverse (hΛ : 0 < Λ) (h : Scale f n m) (hb : b ∈ box f a 1)
    {r : Rule f} {t : Rule f.flip} (hr : r.mean Λ ≤ β) (ht : t.mean Λ ≤ β) :
    Approx Λ (box f a 30) (mark Λ r a - mark Λ t b) (25*β) := by
  let j := a.1-4*(f.layers:ℤ)
  let l := (j+↑(8*f.layers)-b.1).toNat
  have hx := abs_le.mp (box_one hb).1
  have h₁ : j ≤ b.1 := by unfold j; omega
  have h₂ : b.1+l = j+↑(8*f.layers) := by unfold l j; omega
  have h₃ : l ≤ 5*f.flip.layers := by unfold l j; simp only [Frame.flip]; omega
  have h₄ : j+↑(4*f.layers) = a.1 := by unfold j; omega
  have h₅ : (r.atPoint a).budget Λ j (4*f.layers) ≤ 4*β := by
    rw [r.atPoint_budget _ hΛ,Nat.cast_ofNat]
    linarith
  have h₆ : (t.atPoint b).budget Λ b.1 l ≤ 5*β := by
    apply (budget_short hΛ t b _ h₃).trans
    rw [Nat.cast_ofNat]
    linarith
  have h₇ : ((r.atPoint a).low (t.atPoint b)).budget Λ j (8*f.layers) ≤ 16*β := by
    apply (Route.low_budget _ _ hΛ _ _).trans
    rw [r.atPoint_budget _ hΛ,show (t.atPoint b).budget Λ j (8*f.layers) = (8:ℕ)*t.mean Λ
      from t.atPoint_budget _ hΛ _ 8,Nat.cast_ofNat]
    linarith
  have he := signed_comparison hΛ (scale_controls h r (mem_box h.drift.le a 1))
    (scale_controls_flip h t hb) (by omega) h₁ h₂ (fun ω => (transverse_order h hb r t ω).1)
    (fun ω => (transverse_order h hb r t ω).2) h₅ h₆ h₇
  rw [show 4*β+5*β+16*β = 25*β by ring] at he
  unfold mark
  exact h₄ ▸ he

end
end KPZ.Local
