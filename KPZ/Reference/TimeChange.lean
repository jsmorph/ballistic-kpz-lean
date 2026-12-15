module

public import KPZ.Reference.StrongLaw

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles
open Response (walk)

variable {x : Row} {ε y : ℝ}

def position (n : ℕ) (i : ℤ) := (i:ℝ)/n^2

def grid (p : ℝ) (n : ℕ) (x : Row) : Row :=
  clock (rate p n) (2*n) x

def input (p : ℝ) (n : ℕ) := sample (rate p n) (2*n)

def scaledInput (p : ℝ) (n : ℕ) (w : Row × Line) (i : ℤ) :=
  walk i (input p n w)/(2*n)

theorem input_exact (p : ℝ) : ∀ᶠ n in atTop, ∀ w : Row × Line, ∀ i,
    scaledInput p n w i = w.2 (grid p n w.1 i) - w.2 0 + p*grid p n w.1 i := by
  filter_upwards [rate_eq p,eventually_gt_atTop 0] with n hr hn w i
  rw [scaledInput,input,sample_walk _ (by positivity),(rate_id hn hr).2]
  rfl

theorem grid_eq (p : ℝ) : ∀ᶠ n in atTop, ∀ x i,
    grid p n x i = (walk i x/(n:ℝ)^2)/correction p n := by
  filter_upwards [rate_eq p,eventually_gt_atTop 0] with n hr hn x i
  rw [grid,clock,duration,div_div,div_div,← (rate_id hn hr).1]
  ring

theorem Regular.grid_bound (hx : Regular x) (p : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, |grid p n x i - position n i| ≤ ε*(1+|position n i|) := by
  obtain ⟨C,_,hC⟩ := hx (ε/4) (by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop
  have hs := ((tendsto_const_nhds (x := C)).div_atTop ht).eventually_lt_const
    (by positivity : 0 < ε/4)
  filter_upwards [grid_eq p,hs,(correction_tendsto p).eventually_const_lt
    (by norm_num : (1/2:ℝ) < 1),(correction_tendsto p).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < ε/4)),ht.eventually_gt_atTop 0]
    with n he h₁ h₂ h₃ hn i
  have hc : 0 < correction p n := by linarith
  rw [Real.dist_eq,abs_sub_comm] at h₃
  have hm : |walk i x/(n:ℝ)^2-position n i| ≤ ε/4 + ε/4*|position n i| := by
    rw [position,← sub_div,abs_div,abs_div,abs_of_pos hn]
    have h := div_le_div_of_nonneg_right (hC i) hn.le
    rw [add_div,mul_div_assoc] at h
    exact h.trans (add_le_add_left h₁.le _)
  rw [he,div_sub' hc.ne',abs_div,abs_of_pos hc,div_le_iff₀ hc]
  refine (le_of_eq (congrArg abs (show _ =
      (walk i x/(n:ℝ)^2-position n i)+(1-correction p n)*position n i by ring))).trans
    ((abs_add_le _ _).trans ?_)
  rw [abs_mul]
  have h₄ := mul_le_mul_of_nonneg_right h₃.le (abs_nonneg (position n i))
  have h₅ := mul_le_mul_of_nonneg_left h₂.le
    (by positivity : 0 ≤ ε*(1+|position n i|))
  linarith

theorem Regular.grid_limit (hx : Regular x) (p : ℝ) {α : Type*} {l : Filter α}
    {N : α → ℕ} {j : α → ℤ} (hN : Tendsto N l atTop)
    (hj : Tendsto (fun m => position (N m) (j m)) l (𝓝 y)) :
    Tendsto (fun m => grid p (N m) x (j m)) l (𝓝 y) := by
  have ht : Tendsto (fun m => grid p (N m) x (j m) - position (N m) (j m)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hd : 0 < 2+|y| := by positivity
    have ha := hx.grid_bound p (show 0 < δ/(2+|y|) by positivity)
    filter_upwards [hN.eventually ha,hj.abs.eventually_lt_const
      (by linarith : |y| < 1+|y|)] with m hm hy
    rw [Real.dist_eq,sub_zero]
    exact (hm _).trans_lt (by
      rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
      exact mul_lt_mul_of_pos_left (by linarith) hδ)
  simpa [sub_add_cancel] using ht.add hj

theorem Regular.input_limit (hx : Regular x) (p : ℝ) (f : Line) {α : Type*} {l : Filter α}
    {N : α → ℕ} {j : α → ℤ} (hN : Tendsto N l atTop)
    (hj : Tendsto (fun m => position (N m) (j m)) l (𝓝 y)) :
    Tendsto (fun m => scaledInput p (N m) (x,f) (j m)) l (𝓝 (f y-f 0+p*y)) := by
  have ht := hx.grid_limit p (j := j) hN hj
  apply (((f.continuous.tendsto y).comp ht).sub_const (f 0) |>.add (ht.const_mul p)).congr'
  filter_upwards [hN.eventually (input_exact p)] with m hm
  exact (hm (x,f) (j m)).symm

end
end KPZ.Reference
