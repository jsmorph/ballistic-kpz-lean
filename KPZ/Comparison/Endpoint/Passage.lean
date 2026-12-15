module

public import KPZ.Comparison.Endpoint.Increment

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}
  {h v S T' : ℝ≥0} {a' R L : ℝ} {x' : ℤ} {ρ : Timeline}
  {d d' : ℝ} {y' : ℤ}

def passage (a d : ℝ) (x y : ℤ) (ρ : Timeline) := Q0 (duration a d) x y (ρ (a,d))

@[fun_prop] theorem measurable_passage (a d : ℝ) (x y : ℤ) : Measurable (passage a d x y) :=
  (measurable_Q0 _ _ _).comp (measurable_pi_apply _)

theorem span (ha : a ≤ d) : (duration a d : ℝ) = d-a := Real.coe_toNNReal _ (sub_nonneg.mpr ha)

theorem span_pos (ha : a < d) : 0 < duration a d :=
  Real.toNNReal_pos.mpr (sub_pos.mpr ha)

theorem forward (ha : a ≤ d) (ρ : Timeline) (x y : ℤ) :
    cost false (duration a d) (piece false a (duration a d) ρ) x y = passage a d x y ρ := by
  simp only [piece,Bool.false_eq_true,↓reduceIte,span ha,add_sub_cancel]
  rfl

theorem backward (ha : a ≤ d) (ρ : Timeline) (x y : ℤ) :
    cost true (duration a d) (piece true (-d) (duration a d) ρ) y x = passage a d x y ρ := by
  simp only [piece,↓reduceIte,span ha,neg_neg,show -d+(d-a) = -a by ring]
  rfl

def PairBound (a d : ℝ) (x y : ℤ) (a' d' : ℝ) (x' y' : ℤ) (E : ℝ) (ρ : Timeline) :=
  |passage a d x y ρ - passage a' d' x' y' ρ| ≤ E

def OnScale (D a d : ℝ) (x y : ℤ) := |(y:ℝ)-x| ≤ D*spatialWidth (duration a d)

theorem Hypotheses.either (hh : Hypotheses) (hD : 1 ≤ D) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ r : ℝ, 1 ≤ r → ∀ h : ℝ≥0, 1 ≤ h →
      ∀ a d a' d' : ℝ, a < d → a' < d' → |a-a'| ≤ h → |d-d'| ≤ h →
      ∀ x y x' y' : ℤ, OnScale D a d x y → OnScale D a' d' x' y' →
        |(x:ℝ)-x'| ≤ spatialWidth h → |(y:ℝ)-y'| ≤ spatialWidth h →
        (a = a' ∧ x = x' ∨ d = d' ∧ y = y') →
        Except process (C*exp (-r)) (PairBound a d x y a' d' x' y' (C*r^p*beta h)) := by
  obtain ⟨C,p,hC,hp,hi⟩ := hh.increment hD
  refine ⟨C,p,hC,hp,?_⟩
  intro r hr h ht a d a' d' ha ha' hs he x y x' y' hx hy hx' hy' hh
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hw := hi r hr h ht true (-d) (-d') _ _ (span_pos ha) (span_pos ha')
      (by rw [span ha.le,span ha'.le]; ring)
      (by rwa [span ha.le,span ha'.le,sub_sub_sub_cancel_right])
      y y' x (by rw [abs_sub_comm]; exact hx) (by rw [abs_sub_comm]; exact hy) hy'
    apply hw.imp
    intro ρ hρ
    rw [Increment,backward ha.le,backward ha'.le] at hρ
    exact hρ
  · have hw := hi r hr h ht false a a' _ _ (span_pos ha) (span_pos ha')
      (by rw [span ha.le,span ha'.le]; ring)
      (by rw [span ha.le,span ha'.le,show d-a-(d-a') = a'-a by ring,abs_sub_comm]; exact hs)
      x x' y hx hy hx'
    apply hw.imp
    intro ρ hρ
    rw [Increment,forward ha.le,forward ha'.le] at hρ
    exact hρ

end
end KPZ.Comparison.Endpoint
