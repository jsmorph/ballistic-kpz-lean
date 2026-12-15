module

public import KPZ.Response.ShellJoin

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

def overhead := 4 + speed + 4*incline (1/2)

theorem overhead_one : 1 ≤ overhead := by
  unfold overhead
  linarith only [speed_pos,cone_half.incline_nonneg]

variable {S : Set ℝ} {y : Input} {R : ℝ≥0} {ε a b B E : ℝ}

theorem wait_reaches (hy : Sampled S y) (ha : a ∈ S) (hb : b ∈ S) (x : ℤ) :
    passageScore x x (read y a b) ≠ ⊥ := by
  obtain ⟨n,hn,_⟩ := score_above ((Reversal.score_threshold (hy.depth _ ha _ hb x)).mpr
    ⟨∅,Leg.wait _ _⟩)
  rw [hn]
  exact WithBot.coe_ne_bot

theorem capacity (hy : Sampled S y) (ha : a ∈ S) (hb : b ∈ S) (ht : a < b)
    (hε : 0 ≤ ε) (hE : 1 ≤ E)
    (h : ∀ ⦃i⦄, NearZero R B i → ∀ j,
      Estimate (1/2) ε (duration a b) E E i j (read y a b)) :
    EstimateOn y ε R B a b (overhead*E) := by
  have h₁ : 4*incline (1/2) ≤ 4*incline (1/2)*E :=
    le_mul_of_one_le_right (by linarith only [cone_half.incline_nonneg]) hE
  have h₂ : E ≤ overhead*E := le_mul_of_one_le_left (by linarith) overhead_one
  have h₃ : speed*E + E + 4*incline (1/2) ≤ overhead*E := by
    unfold overhead
    linarith only [h₁,hE]
  have h₄ : 2 ≤ overhead*E := by
    unfold overhead
    linarith only [hE,mul_nonneg speed_pos.le (zero_le_one.trans hE),
      mul_nonneg cone_half.incline_nonneg (zero_le_one.trans hE)]
  constructor
  · intro i w hw hr
    obtain ⟨hu,hv⟩ := hy.cost ha hb ht.le hw rfl
    have hf := (h hr.start _).lower hu
    rw [span ht.le] at hf
    linarith only [hf,hv,h₂]
  rcases lt_or_ge (b-a) E with hshort|hlong
  · refine ⟨0,by simp; linarith,by simp only [Nat.cast_zero,mul_zero,zero_add]; exact hshort.le.trans h₂,?_⟩
    intro i j hi hj hx
    rw [Nat.cast_zero,abs_nonpos_iff,sub_eq_zero,Int.cast_inj] at hx
    subst j
    obtain ⟨w,hw,he,_⟩ := hy.best ha hb ht.le (wait_reaches hy ha hb i)
    refine ⟨w,hw,he,?_⟩
    rw [sub_self,cone_half.bill_zero,mul_zero,zero_add,earned]
    linarith only [h₃,hE,mul_le_mul_of_nonneg_left hshort.le speed_pos.le,
      Nat.cast_nonneg (α := ℝ) (score w)]
  let n := ⌊(b-a)/2⌋₊
  have hn : 2*(n:ℝ) ≤ b-a := by
    have hh : (n:ℝ) ≤ (b-a)/2 := Nat.floor_le (by linarith)
    linarith only [hh]
  have hn' : b-a ≤ 2*n+overhead*E := by
    have hh : (b-a)/2 < n+1 := Nat.lt_floor_add_one _
    linarith only [hh,h₄]
  refine ⟨n,hn,hn',?_⟩
  intro i j hi hj hx
  have hz : |(j:ℝ)-i| ≤ 1/2*(duration a b:ℝ) := by
    rw [span ht.le]
    linarith only [hx,hn]
  have hr := (h hi j).truePath hz (by rw [span ht.le]; exact hlong)
  obtain ⟨w,hw,he,hw'⟩ := hy.best ha hb ht.le hr
  refine ⟨w,hw,he,?_⟩
  have hu := (h hi j).upper hz
  rw [hw',span ht.le] at hu
  have hbill : bill (1/2) (b-a) ((j:ℝ)-i) ≤ bill (1/2) (2*n) ((j:ℝ)-i) := by
    rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ 2*n) with hz'|hz'
    · have hev : (j:ℝ)-i = 0 := by linarith [abs_nonneg ((j:ℝ)-i),abs_le.mp hx]
      rw [hev,cone_half.bill_zero,cone_half.bill_zero]
    exact cone_half.bill_decreasing hz' hn _
  linarith only [hu,h₃,mul_nonneg speed_pos.le (zero_le_one.trans hE),
    mul_le_mul_of_nonneg_left hbill (by positivity : 0 ≤ 1+ε)]

end Shell

end Coordinates

end Response

end
end KPZ
