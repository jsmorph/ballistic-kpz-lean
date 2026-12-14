module

public import KPZ.Fields.Monge
public import KPZ.Intervals.Covariance

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Equilibrium

theorem B_even (t : ℝ≥0) (x : ℤ) : B t (-x) = B t x := by
  let e := reflection 0
  have h := relabel_clocks e.site t
  unfold B
  rw [← integral_preserving (reverse_clocks t) (measurable_Q0 _ _ _),
    ← integral_preserving ((reverse_clocks t).comp h) (measurable_Q0 t 0 x)]
  apply integral_congr_ae
  filter_upwards [regular_ae t,h.quasiMeasurePreserving.ae (regular_ae t)] with ω hω he
  have hp := e.passage_eq hω he x 0
  have h₁ : e.site 0 = 0 := by change (0 : ℤ)-0 = 0; simp
  have h₂ : e.site x = -x := by change (0 : ℤ)-x = -x; simp
  rw [h₁,h₂] at hp
  simp only [Function.comp_apply,Q0,score0,hp]

theorem B_abs (t : ℝ≥0) (x : ℤ) : B t |x| = B t x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,B_even]

def MeanMonge (t : ℝ≥0) (R e : ℝ) : Prop :=
  ∀ a b c d : ℤ, a ≤ b → c ≤ d → |(d : ℝ)-a| ≤ R → |(c : ℝ)-b| ≤ R →
    B t (c-a) + B t (d-b) ≤ B t (d-a) + B t (c-b) + e

variable {t : ℝ≥0} {R e : ℝ} {x a b : ℤ}

theorem MeanMonge.ordered (h : MeanMonge t R e) (he : 0 ≤ e)
    (hx : |(x : ℝ)| ≤ |(a : ℝ)|) (ha : |(a : ℝ)| ≤ R) :
    B t x ≤ B t a + e := by
  have hh : |x| ≤ |a| := by exact_mod_cast hx
  have hu : |((|a| : ℤ) : ℝ) - ↑(0 : ℤ)| ≤ R := by simpa using ha
  have hv : |((|x| : ℤ) : ℝ) - ↑(|a|+|x| : ℤ)| ≤ R := by
    rw [Int.cast_add,sub_add_cancel_right]
    simpa using ha
  have hm := h 0 (|a|+|x|) |x| |a| (by positivity) hh hu hv
  rw [sub_zero,sub_zero,sub_add_cancel_left,sub_add_cancel_right,B_even,B_even,B_abs,B_abs] at hm
  linarith

private theorem MeanMonge.pair_nonneg (h : MeanMonge t R e) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hd : 2*x ≤ a+b) (ha : |(a : ℝ)| ≤ R) (hb : |(b : ℝ)| ≤ R)
    (hab : a ≤ b) :
    2 * B t x ≤ B t a + B t b + 2*e := by
  by_cases hu : x ≤ a
  · have h₁ := h.ordered he (show |(x : ℝ)| ≤ |(a : ℝ)| by
      exact_mod_cast (show |x| ≤ |a| by rw [abs_of_nonneg hx]; exact hu.trans (le_abs_self _))) ha
    have h₂ := h.ordered he (show |(x : ℝ)| ≤ |(b : ℝ)| by
      exact_mod_cast (show |x| ≤ |b| by rw [abs_of_nonneg hx]; exact (hu.trans hab).trans (le_abs_self _))) hb
    linarith
  let y := 2*x-a
  have hy : |(y : ℝ)| ≤ |(b : ℝ)| := by
    exact_mod_cast (show |y| ≤ |b| by unfold y; rw [abs_of_nonneg (by omega : 0 ≤ 2*x-a)]; exact (by omega : 2*x-a ≤ b).trans (le_abs_self _))
  have h₁ := h.ordered he hy hb
  have hm := h 0 (x-a) x y (by omega) (by unfold y; omega)
    (by simpa using hy.trans hb)
    (by rw [← Int.cast_sub,show x-(x-a) = a by omega]; exact ha)
  rw [sub_zero,sub_zero,show y-(x-a) = x by unfold y; omega,show x-(x-a) = a by omega] at hm
  linarith

theorem MeanMonge.pair (h : MeanMonge t R e) (he : 0 ≤ e)
    (hd : 2*|x| ≤ a+b) (ha : |(a : ℝ)| ≤ R) (hb : |(b : ℝ)| ≤ R) :
    2 * B t x ≤ B t a + B t b + 2*e := by
  rw [← B_abs t x]
  rcases le_total a b with hab|hab
  · exact h.pair_nonneg he (abs_nonneg _) hd ha hb hab
  · rw [add_comm (B t a)]
    exact h.pair_nonneg he (abs_nonneg _) (by rwa [add_comm]) hb ha hab

theorem mean_pair :
    ∀ᶠ t : ℝ≥0 in atTop, ∀ x a b : ℤ, 2*|x| ≤ a+b →
      |(a : ℝ)| ≤ t/2 → |(b : ℝ)| ≤ t/2 →
      2 * B t x ≤ B t a + B t b + 2 := by
  have hq : (1/2 : ℝ) < 1 := by norm_num
  filter_upwards [mean_monge hq] with t hm x a b hx ha hb
  have hh : MeanMonge t ((1/2 : ℝ)*t) (exp (-(reachRate (1/2)/2)*t)) := hm
  have he := hh.pair (exp_pos _).le hx (by linarith) (by linarith)
  have hs : exp (-(reachRate (1/2)/2)*(t : ℝ)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos (reachRate_pos hq)).le) t.coe_nonneg)
  linarith

end
end KPZ.Fields
