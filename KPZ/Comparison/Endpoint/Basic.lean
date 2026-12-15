module

public import KPZ.Comparison.Endpoint.Events

@[expose] public section

namespace KPZ.Comparison.Endpoint

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals

variable {b : Bool} {M T t u : ℝ≥0} {x y z : ℤ} {ω η ξ : Slice}
  {A C D H P α c E F G a p q δ r : ℝ}

/-- With the last endpoint fixed, read the score matrix in transposed order. -/
def scoreAt (b : Bool) (ω : Slice) (x y : ℤ) :=
  if b then passageScore y x ω else passageScore x y ω

def cost (b : Bool) (t : ℝ≥0) (ω : Slice) (x y : ℤ) : ℝ :=
  speed*t - ((scoreAt b ω x y).unbotD 0 : ℕ)

def reaches (b : Bool) (ω : Slice) (x y : ℤ) := scoreAt b ω x y ≠ ⊥

theorem reaches.exists (h : reaches b ω x y) : ∃ k : ℕ, scoreAt b ω x y = ↑k := by
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp h
  exact ⟨k,hk.symm⟩

theorem cost_eq {k : ℕ} (h : scoreAt b ω x y = ↑k) :
    cost b t ω x y = speed*t - (k : ℝ) := by simp [cost,h]

theorem cost_upper (b : Bool) (t : ℝ≥0) (ω : Slice) (x y : ℤ) :
    cost b t ω x y ≤ speed*t :=
  sub_le_self _ (Nat.cast_nonneg _)

@[simp] theorem scoreAt_not (b : Bool) (ω : Slice) (x y : ℤ) :
    scoreAt (!b) ω x y = scoreAt b ω y x := by cases b <;> rfl

@[simp] theorem cost_not (b : Bool) (t : ℝ≥0) (ω : Slice) (x y : ℤ) :
    cost (!b) t ω x y = cost b t ω y x := by cases b <;> rfl

@[simp] theorem reaches_not (b : Bool) (ω : Slice) (x y : ℤ) :
    reaches (!b) ω x y ↔ reaches b ω y x := by cases b <;> rfl

def fromSiteAt (x : ℤ) := relabel (Equiv.addRight x)

theorem fromSiteAt_law (x : ℤ) (t : ℝ≥0) : MeasurePreserving (fromSiteAt x) (clocks t) (clocks t) :=
  relabel_clocks _ _

@[simp] theorem scoreAt_shift (b : Bool) (ω : Slice) (x y z : ℤ) :
    scoreAt b (fromSiteAt z ω) x y = scoreAt b ω (x+z) (y+z) := by
  cases b <;> exact score_shift _ _ _ _

@[simp] theorem cost_shift (b : Bool) (t : ℝ≥0) (ω : Slice) (x y z : ℤ) :
    cost b t (fromSiteAt z ω) x y = cost b t ω (x+z) (y+z) := by
  simp only [cost,scoreAt_shift]

@[simp] theorem reaches_shift (b : Bool) (ω : Slice) (x y z : ℤ) :
    reaches b (fromSiteAt z ω) x y ↔ reaches b ω (x+z) (y+z) := by
  simp only [reaches,scoreAt_shift]

theorem shape_symm (t : ℝ≥0) (x y : ℤ) :
    shapeCost t x y = shapeCost t y x := by
  rw [shapeCost,shapeCost,← loss_abs,← loss_abs (((x : ℝ)-y)/t),abs_div,abs_div,abs_sub_comm]

theorem shape_nn (ht : 0 < t) (h : |(y : ℝ)-x| ≤ t) : 0 ≤ shapeCost t x y := by
  apply shapeCost_nonneg
  rw [abs_div,abs_of_pos (NNReal.coe_pos.mpr ht),div_le_one (NNReal.coe_pos.mpr ht)]
  exact h

end
end KPZ.Comparison.Endpoint
