module

public import KPZ.ShortRows.Loop

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields

structure Recipe (D : ℝ) where
  size : 2 ≤ D
  width : ℝ
  fee : ℝ
  C : ℝ
  p : ℝ
  wide : 0 < width
  positive : 0 < fee
  constant : 1 ≤ C
  power : 1 ≤ p
  loops : ∀ H : ℝ, 1 ≤ H → ∀ᶠ s : ℝ≥0 in atTop, Loops width fee H s
  prices : ∀ᶠ s : ℝ≥0 in atTop, Estimates (D+1) (3*(4*D+width+10)) C p s

theorem recipe {D : ℝ} (hD : 2 ≤ D) : Nonempty (Recipe D) := by
  obtain ⟨W,U,hW,hU,h⟩ := loops
  obtain ⟨C,p,hC,hp,he⟩ := estimates (show 1 ≤ D+1 by linarith)
    (show 1 ≤ 3*(4*D+W+10) by linarith)
  exact ⟨hD,W,U,C,p,hW,hU,hC,hp,h,he⟩

namespace Recipe

variable {D : ℝ} (P : Recipe D)

def reach := 4*D+P.width+10

def base (K : ℕ) := 10*log K

def next (Y : ℝ) := (Y^P.p)^3

def score (Y : ℝ) := P.C*Y^P.p

def level (K : ℕ) (b : Bool) := if b then P.next (base K) else base K

def target (K : ℕ) (b : Bool) := 12*P.score (P.level K b)

def post (K : ℕ) (b : Bool) := P.next (P.level K b)

def expense (K : ℕ) (b : Bool) := exp (P.fee*(P.target K b)^2)

def charge (K : ℕ) := P.score (P.post K true)

def large (Y : ℝ) := 20 + P.fee*(12*P.C)^2 ≤ Y

variable {P} {Y : ℝ} {K : ℕ}

theorem reach_ge (P : Recipe D) : 1 ≤ P.reach := by
  unfold reach
  linarith [P.size,P.wide]

theorem large.huge (h : P.large Y) : 20 ≤ Y :=
  le_trans (le_add_of_nonneg_right (mul_nonneg P.positive.le (sq_nonneg _))) h

theorem large.one (h : P.large Y) : 1 ≤ Y := by linarith [h.huge]

theorem large.score (h : P.large Y) : 1 ≤ P.score Y :=
  one_le_mul_of_one_le_of_one_le P.constant (one_le_rpow h.one (zero_le_one.trans P.power))

theorem large.scale (h : P.large Y) :
    20*Y + P.fee*(12*P.score Y)^2 ≤ P.next Y := by
  have hy : Y ≤ Y^P.p := by simpa using Real.rpow_le_rpow_of_exponent_le h.one P.power
  have ht := h.huge.trans hy
  have hu := h.trans hy
  have hv : Y ≤ (Y^P.p)^2 := hy.trans (by nlinarith only [ht])
  unfold Recipe.score next
  linarith only [hv,mul_le_mul_of_nonneg_right hu (sq_nonneg (Y^P.p))]

theorem large.next_le (h : P.large Y) : 20*Y ≤ P.next Y :=
  (le_add_of_nonneg_right (mul_nonneg P.positive.le (sq_nonneg _))).trans h.scale

theorem large.le (h : P.large Y) : Y ≤ P.next Y := by linarith [h.next_le,h.one]

theorem large.next (h : P.large Y) : P.large (P.next Y) := h.trans h.le

theorem large.grow (h : P.large Y) : 20*P.score Y ≤ P.score (P.next Y) := by
  have hc := zero_lt_one.trans_le P.constant
  have hy := zero_lt_one.trans_le h.one
  have hi := rpow_le_rpow (by positivity) h.next_le (zero_le_one.trans P.power)
  rw [mul_rpow (by norm_num) hy.le] at hi
  have ht : (20:ℝ) ≤ 20^P.p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 20) P.power
  unfold Recipe.score
  linarith only [mul_le_mul_of_nonneg_left hi hc.le,mul_le_mul_of_nonneg_right ht
    (show 0 ≤ P.C*Y^P.p by positivity)]

theorem large.level (h : P.large (base K)) (b : Bool) : P.large (P.level K b) := by
  cases b
  · exact h
  · exact h.next

theorem large.target (h : P.large (base K)) (b : Bool) : 1 ≤ P.target K b := by
  unfold Recipe.target
  linarith [(h.level b).score]

theorem large.pre (h : P.large (base K)) (b : Bool) : base K ≤ P.level K b := by
  cases b
  · exact le_rfl
  · exact h.le

theorem large.post (h : P.large (base K)) (b : Bool) :
    base K ≤ P.post K b ∧ P.post K b ≤ P.post K true := by
  refine ⟨(h.pre b).trans (h.level b).le,?_⟩
  cases b
  · exact h.next.le
  · exact le_rfl

theorem large.prob (h : P.large (base K)) (b : Bool) :
    P.expense K b * (P.C * exp (-P.post K b)) ≤ P.C*exp (-base K) := by
  rw [expense,mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans P.constant)
  rw [exp_le_exp,Recipe.target,Recipe.post]
  linarith only [(h.level b).scale,h.pre b,h.one]

theorem large_atTop (P : Recipe D) : ∀ᶠ K : ℕ in atTop, P.large (base K) := by
  filter_upwards [(tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (20+P.fee*(12*P.C)^2)] with K hk
  unfold large base
  change _ ≤ log (K:ℝ) at hk
  linarith [mul_nonneg P.positive.le (sq_nonneg (12*P.C))]

end Recipe

end
end KPZ.ShortRows
