module

public import KPZ.Range.Modulus

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals
open Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {s : ℝ≥0} {C p r D A U H G R q v d t : ℝ} {i j o : ℤ} {S : Set ℝ}
  {ω : Slice} {ρ : Timeline} {B : Box} {m k : ℕ} {w : List Move}
variable {L ε δ : ℝ} {ν : Slice} {h : ℝ≥0} {x y x' y' : ℤ}

abbrev Bin (A d : ℝ) := Fin (⌊2*A*d⌋₊+1)

def index (A d z : ℝ) := ⌊(z+A)*d⌋₊

theorem index_small {z : ℝ} (hd : 0 < d) (hz : z ≤ A) : index A d z < ⌊2*A*d⌋₊+1 :=
  Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hd.le))

theorem index_bound {z w : ℝ} (hd : 0 < d) (hw : -A ≤ w)
    (he : index A d z = index A d w) : z-w ≤ 1/d := by
  have h₁ := Nat.lt_floor_add_one ((z+A)*d)
  unfold index at he
  rw [he] at h₁
  rw [le_div_iff₀ hd]
  linarith only [h₁,Nat.floor_le (mul_nonneg (by linarith : 0 ≤ w+A) hd.le)]

def site (s : ℝ≥0) (L R : ℝ) (x : ℤ) := index L R (x/spatialWidth s)

def level (s : ℝ≥0) (A ε : ℝ) (k : ℕ) := index A ε⁻¹ ((speed*s-k)/beta s)

theorem normalized (hs : 0 < s) (hx : Near s L x) : |(x:ℝ)/spatialWidth s| ≤ L := by
  rw [abs_div,abs_of_pos (spatialWidth_pos hs),div_le_iff₀ (spatialWidth_pos hs)]
  exact hx

theorem site_small (hs : 0 < s) (hR : 0 < R) (hx : Near s L x) :
    site s L R x < ⌊2*L*R⌋₊+1 :=
  index_small hR (abs_le.mp (normalized hs hx)).2

theorem site_bound (hs : 0 < s) (hR : 0 < R) (hx : Near s L x) (hx' : Near s L x')
    (he : site s L R x' = site s L R x) : |(x':ℝ)-x| ≤ spatialWidth s / R := by
  have hl := (abs_le.mp (normalized hs hx)).1
  have hr := (abs_le.mp (normalized hs hx')).1
  have h₀ : |(x':ℝ)/spatialWidth s-x/spatialWidth s| ≤ 1/R :=
    abs_sub_le_iff.mpr ⟨index_bound hR hl he,index_bound hR hr he.symm⟩
  have hw := spatialWidth_pos hs
  rw [← sub_div,abs_div,abs_of_pos hw,div_le_iff₀ hw] at h₀
  exact h₀.trans_eq (by ring)

theorem level_small (hε : 0 < ε) (hk : |speed*s-k| ≤ A*beta s) :
    level s A ε k < ⌊2*A*ε⁻¹⌋₊+1 :=
  index_small (inv_pos.mpr hε) ((div_le_iff₀ (beta_pos s)).mpr (abs_le.mp hk).2)

theorem level_bound {l : ℕ} (hε : 0 < ε) (hk : |speed*s-k| ≤ A*beta s)
    (he : level s A ε l = level s A ε k) :
    speed*s-l ≤ speed*s-k + ε*beta s := by
  have hb := beta_pos s
  have hl : -A ≤ (speed*s-k)/beta s := by
    rw [le_div_iff₀ hb,neg_mul]
    exact (abs_le.mp hk).1
  have hh := index_bound (inv_pos.mpr hε) hl he
  rw [← sub_div,one_div,inv_inv,div_le_iff₀ hb] at hh
  linarith

abbrev Labels (L R A ε : ℝ) := Bin L R × Bin L R × Bin A ε⁻¹

def record (s : ℝ≥0) (B : Box) (L R A ε : ℝ) (l : History) (b : Labels L R A ε) : Bool := by
  classical
  exact decide (∃ x ∈ B, ∃ y ∈ B, ∃ k, Leg l x y k ∧ site s L R x = b.1.val ∧
    site s L R y = b.2.1.val ∧ level s A ε k = b.2.2.val)

theorem recorded {l : History} {b : Labels L R A ε} :
    record s B L R A ε l b = true ↔ ∃ x ∈ B, ∃ y ∈ B, ∃ k, Leg l x y k ∧
      site s L R x = b.1.val ∧ site s L R y = b.2.1.val ∧ level s A ε k = b.2.2.val := by
  classical
  simp only [record,decide_eq_true_eq]

end
end KPZ.Range
