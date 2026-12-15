module

public import KPZ.Response.ShellPiece

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Calibration Fields Comparison.Endpoint Comparison.Shape Annulus Geometry
open Band

def Cover (S : Set ℝ) (y : Input) (ε : ℝ) (R : ℝ≥0) (B H u v E : ℝ) :=
  ∀ ⦃a b⦄, a ∈ S → b ∈ S → u ≤ a → a < b → b ≤ v → b-a ≤ H → EstimateOn y ε R B a b E

variable {S : Set ℝ} {y : Input} {R : ℝ≥0} {ε B H u v w E F : ℝ}

theorem Cover.merge (h : Cover S y ε R B H u v E) (h' : Cover S y ε R B H v w F)
    (hy : Sampled S y) (hv : v ∈ S) (he : 0 ≤ E) (hf : 0 ≤ F)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) : Cover S y ε R B H u w (E+F) := by
  intro a b ha hb hu ht hw hH
  rcases le_or_gt b v with hl|hl
  · exact (h ha hb hu ht hl hH).mono (le_add_of_nonneg_right hf)
  rcases le_or_gt v a with hr|hr
  · exact (h' ha hb hr ht hw hH).mono (le_add_of_nonneg_left he)
  exact (h ha hv hu hr le_rfl (by linarith only [hl,hH])).append
    (h' hv hb le_rfl hl hw (by linarith only [hr,hH])) hy ha hv hb hr hl hε hε'

theorem rational_power (hq : ∀ q : ℚ, (q:ℝ) ∈ S) (k : ℕ) :
    (2:ℝ)^k ∈ S ∧ -((2:ℝ)^k) ∈ S :=
  ⟨by simpa using hq (2^k),by simpa using hq (-(2^k))⟩

namespace ComparisonData

variable {d : ComparisonData} {D j k l : ℕ}

def sum (d : ComparisonData) (j k : ℕ) := ∑ i ∈ Finset.range (j+1), d.ratio i k

theorem sum_nonneg (d : ComparisonData) (j k : ℕ) : 0 ≤ d.sum j k :=
  Finset.sum_nonneg fun i _ => (d.ratio_pos i k).le

theorem window (hy : Sampled S y) (hq : ∀ q : ℚ, (q:ℝ) ∈ S)
    (h : Controlled S d.ε d.C d.p d.Z D l y) (hk : k < D)
    (hB : 0 ≤ B) (hH : 1 ≤ H) (hj : j ≤ k) :
    Cover S y d.ε (dyad k) B H (-((2:ℝ)^j)) (2^j)
      (2*d.base k l B H * d.sum j k) := by
  have hh (m : ℕ) (hm : m ≤ k) (σ : Bool) :
      Cover S y d.ε (dyad k) B H (strip S m σ).u (strip S m σ).v
        (d.base k l B H * d.ratio m k) :=
    fun _ _ ha hb hu ht hw hb' => piece (σ := σ) hy h hk hm ⟨ha,hb,hu,ht,hw⟩ hB hH hb'
  have hb := d.base_pos k l hB (zero_lt_one.trans_le hH)
  induction j with
  | zero =>
    have h₁ := hh 0 hj false
    have h₂ := hh 0 hj true
    have hr := d.ratio_pos 0 k
    simp only [strip,lower,Nat.cast_zero,Nat.cast_one,neg_zero,pow_zero,Bool.false_eq_true,
      ite_false,ite_true] at h₁ h₂
    have h₀ : (0:ℝ) ∈ S := by simpa using hq 0
    rw [sum,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,
      show 2*d.base k l B H * d.ratio 0 k =
        d.base k l B H * d.ratio 0 k + d.base k l B H * d.ratio 0 k by ring]
    exact h₁.merge h₂ hy h₀ (by positivity) (by positivity) d.pos.le d.small
  | succ j ih =>
    have h₁ := hh (j+1) hj false
    have h₂ := hh (j+1) hj true
    simp [strip,lower] at h₁ h₂
    obtain ⟨hp,hn⟩ := rational_power hq j
    have hr := d.ratio_pos (j+1) k
    have hu := d.sum_nonneg j k
    have h₃ := h₁.merge (ih (Nat.le_of_succ_le hj)) hy hn (by positivity) (by positivity)
      d.pos.le d.small
    convert h₃.merge h₂ hy hp (by positivity) (by positivity) d.pos.le d.small using 1
    rw [sum,Finset.sum_range_succ,sum]
    ring

end ComparisonData

end Shell

end Coordinates

end Response

end
end KPZ
