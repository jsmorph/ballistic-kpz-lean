module

public import KPZ.Reference.Clock
public import Mathlib.Probability.StrongLaw

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Response (walk)

theorem clock_average {j : ℕ → ℤ} (hj : Function.Injective j) :
    ∀ᵐ x ∂iid (expMeasure 1),
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, x (j i))/(n:ℝ)) atTop (𝓝 1) := by
  have hm (k : ℕ) : MeasurePreserving (fun x : Row => x (j k)) (iid (expMeasure 1))
      (expMeasure 1) := measurePreserving_eval_infinitePi _ _
  have he : HasMean (expMeasure 1) id 1 := by
    obtain ⟨hi,he⟩ := integrable_and_integral_id_expMeasure (by norm_num : (0:ℝ) < 1)
    exact ⟨hi,he.trans (by norm_num)⟩
  have hi : iIndepFun (fun i (x : Row) => x i) (iid (expMeasure 1)) :=
    iIndepFun_infinitePi (X := fun _ : ℤ => id) fun _ => measurable_id
  have hh := he.comp (hm 0)
  have hl := strong_law_ae_real (fun i (x : Row) => x (j i)) hh.1
    (fun i k hik => hi.indepFun (hj.ne hik))
    (fun k => ⟨(hm k).measurable.aemeasurable,(hm 0).measurable.aemeasurable,
      (hm k).map_eq.trans (hm 0).map_eq.symm⟩)
  have he : (∫ x, x (j 0) ∂iid (expMeasure 1)) = 1 := hh.2
  rw [he] at hl
  exact hl

theorem walk_pos_sum (x : Row) (n : ℕ) :
    walk n x = ∑ i ∈ Finset.range n, x (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := walk_one x (n+1)
    rw [add_sub_cancel_right] at he
    rw [Nat.cast_succ,Finset.sum_range_succ,← ih]
    linarith

theorem walk_neg_sum (x : Row) (n : ℕ) :
    walk (-(n:ℤ)) x = -∑ i ∈ Finset.range n, x (-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := walk_one x (-n)
    rw [Nat.cast_succ,neg_add_rev,Finset.sum_range_succ]
    rw [show (-1:ℤ) + -↑n = -↑n-1 by omega]
    linarith

def Regular (x : Row) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℤ,
    |walk i x - i| ≤ C + ε*|(i:ℝ)|

theorem average_bound {u : ℕ → ℝ} (hu : Tendsto (fun n => u n / n) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |u n - n| ≤ C + ε*n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hu.eventually (Metric.ball_mem_nhds _ hε)).and (eventually_gt_atTop 0))
  let C := ∑ n ∈ Finset.range N, |u n - n|
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C,hc,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact (Finset.single_le_sum (f := fun i => |u i - i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hn)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨ha,hb⟩ := hN n hn
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hb
  rw [Real.dist_eq,div_sub' hp.ne',mul_one,abs_div,abs_of_pos hp,
    div_lt_iff₀ hp] at ha
  exact ha.le.trans (le_add_of_nonneg_left hc)

theorem regular_ae : ∀ᵐ x ∂iid (expMeasure 1), Regular x := by
  filter_upwards [clock_average (j := fun i => (i:ℤ)+1) (by intro i j h; dsimp at h; omega),
    clock_average (j := fun i => -(i:ℤ)) (by intro i j h; dsimp at h; omega)] with x hp hm
  intro ε hε
  obtain ⟨A,hA,hp⟩ := average_bound (u := fun n => ∑ i ∈ Finset.range n, x (i+1)) hp hε
  obtain ⟨B,hB,hm⟩ := average_bound (u := fun n => ∑ i ∈ Finset.range n, x (-i)) hm hε
  refine ⟨max A B,le_max_of_le_left hA,fun i => ?_⟩
  rcases le_total 0 i with hi|hi
  · rw [← Int.toNat_of_nonneg hi,walk_pos_sum,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg i.toNat : (0:ℝ) ≤ _)]
    exact (hp _).trans (add_le_add_left (le_max_left _ _) _)
  · have he : i = -((-i).toNat:ℤ) := by omega
    rw [he,walk_neg_sum,Int.cast_neg,Int.cast_natCast,neg_sub_neg,abs_sub_comm,abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (-i).toNat : (0:ℝ) ≤ _)]
    exact (hm _).trans (add_le_add_left (le_max_right _ _) _)

end
end KPZ.Reference
