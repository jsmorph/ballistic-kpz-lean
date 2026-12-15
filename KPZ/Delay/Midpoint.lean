module

public import KPZ.Delay.Mean

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.PriceArea

variable {d x y z : ℤ} {b : ℝ}

theorem as_excess (t : ℝ≥0) (x y : ℤ) (b : ℝ) :
    flatMean t x y b = meanExcess (clocks t) (flatLevel x - flatLevel y) b +
      if 0 ≤ b then ∫ ω, flatLevel y ω + b ∂clocks t else ∫ ω, flatLevel x ω ∂clocks t := by
  have hx := (flatLevel_two t x).integrable (by norm_num)
  have hy := (flatLevel_two t y).integrable (by norm_num)
  have hi := excess_integrable ((measurable_flatLevel x).sub (measurable_flatLevel y))
    (hx.sub hy) b
  unfold flatMean meanExcess
  split
  · have hg : Integrable (fun ω => flatLevel y ω + b) (clocks t) := hy.add (integrable_const b)
    rw [← integral_add hi hg]
    apply integral_congr_ae
    filter_upwards with ω
    rw [flatMax,max_eq,ite_eq_left ‹0 ≤ b›]
    rfl
  · rw [← integral_add hi hx]
    apply integral_congr_ae
    filter_upwards with ω
    rw [flatMax,max_eq,ite_eq_right ‹¬0 ≤ b›]
    rfl

theorem shifted_pair (d : ℤ) : (Experiment.pair 0 d).shifted = flatLevel (-1) := by
  ext ω
  simp [Experiment.pair,Experiment.shifted,pricedMax]

theorem priced (t : ℝ≥0) (d : ℤ) (b : ℝ) :
    (Experiment.pair 0 d).priceChange t b = flatMean t (-1) d b - flatMean t 0 d b := by
  have he := (Experiment.pair 0 d).shifted_mean t
  rw [shifted_pair,Experiment.pair_left] at he
  rw [Experiment.priceChange,Experiment.free_B,shifted_pair,Experiment.pair_left,as_excess,as_excess,he]
  exact (add_sub_add_right_eq_sub _ _ _).symm

theorem increment_limit (t : ℝ≥0) (d : ℤ) (b : ℝ) :
    Tendsto (fun M => increment M t d b) atTop (𝓝 ((Experiment.pair 0 d).priceChange t b)) := by
  rw [priced]
  exact (mean_limit extended (fun _ => Finset.subset_insert _ _) _ _ _ _).sub
    (mean_limit (window 0) (fun _ => le_rfl) _ _ _ _)

theorem reflected (hb : (z:ℝ) ≤ b) (hb' : b ≤ (z:ℝ)+1) (x y : ℤ) (ω : Slice) :
    flatMax x y b ω + flatMax x y (2*half z-b) ω = 2*flatMax x y (half z) ω := by
  unfold flatMax flatLevel half
  have h : (seed x ω : ℝ) ≤ seed y ω + z ∨ (seed y ω:ℝ) + z + 1 ≤ seed x ω := by
    exact_mod_cast (show (seed x ω:ℤ) ≤ seed y ω + z ∨
      (seed y ω:ℤ) + z + 1 ≤ seed x ω by omega)
  rcases h with h|h
  · repeat rw [max_eq_right (by linarith)]
    ring
  · repeat rw [max_eq_left (by linarith)]
    ring

theorem mean_reflected (hb : (z:ℝ) ≤ b) (hb' : b ≤ (z:ℝ)+1) (t : ℝ≥0) (x y : ℤ) :
    flatMean t x y b + flatMean t x y (2*half z-b) = 2*flatMean t x y (half z) := by
  unfold flatMean
  rw [← integral_add (flatMax_integrable _ _ _ _) (flatMax_integrable _ _ _ _),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (reflected hb hb' x y))

theorem pair_reflected (hb : (z:ℝ) ≤ b) (hb' : b ≤ (z:ℝ)+1) (t : ℝ≥0) (d : ℤ) :
    (Experiment.pair 0 d).priceChange t b + (Experiment.pair 0 d).priceChange t (2*half z-b) =
      2*(Experiment.pair 0 d).priceChange t (half z) := by
  simp only [priced]
  linarith only [mean_reflected hb hb' t (-1) d,mean_reflected hb hb' t 0 d]

end
end KPZ.Delay
