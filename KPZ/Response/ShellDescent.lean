module

public import KPZ.Response.ShellLoop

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

open Comparison.Motion

theorem dilate (A : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y : ℝ, |y| ≤ A*|x| →
      continued (1/2) y ≤ D*continued (1/2) x := by
  obtain ⟨L,hL,h⟩ := cone_half.doubling Range.estimates.window
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt A (show (1:ℝ) < 2 by norm_num)
  have hp (x : ℝ) (j : ℕ) :
      continued (1/2) (2^j*x) ≤ L^j*continued (1/2) x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
      exact (h _).trans (mul_le_mul_of_nonneg_left ih hL.le)
  refine ⟨L^k,by positivity,fun x y hy => le_trans (cone_half.monotone ?_) (hp x k)⟩
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^k)]
  exact hy.trans (mul_le_mul_of_nonneg_right hk.le (abs_nonneg _))

structure Descent where
  m : ℕ
  K : ℕ
  A : ℝ
  ε : ℝ
  power : K = 2^m
  step : Step (1/2) A K ε
  shrink : ∀ᶠ r : ℝ≥0 in atTop, 64*A*angularWidth (K*r) ≤ angularWidth r
  slow : ∀ x y : ℝ, |y| ≤ A*|x| → continued (1/2) y ≤ K/2*continued (1/2) x

theorem descent : Nonempty Descent := by
  obtain ⟨A,hA,h⟩ := separate superlinear_loss cone_half
  obtain ⟨L,hL,hl⟩ := dilate A
  obtain ⟨s,hs,hs',hd⟩ := angular_contraction.geometric
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one hs.le hs').const_mul (128*A)
  rw [mul_zero] at he
  obtain ⟨m,hm,hm',h₀⟩ := ((ht.eventually_ge_atTop 2).and
    ((ht.eventually_ge_atTop (2*L)).and (he.eventually (gt_mem_nhds zero_lt_one)))).exists
  let K : ℕ := 2^m
  have hK : 2 ≤ (K:ℝ) := by simpa [K] using hm
  have hK' : 0 < (K:ℝ) := by linarith only [hK]
  have hL' : L ≤ (K:ℝ)/2 := by change L ≤ (↑(2^m : ℕ):ℝ)/2; push_cast; linarith only [hm']
  let ε := 1/(16*(K:ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1/4 := by unfold ε; rw [div_le_iff₀ (by positivity)]; linarith only [hK]
  have hf : 2*ε*K ≤ 1/8 := by unfold ε; field_simp; norm_num
  refine ⟨m,K,A,ε,rfl,⟨cone_half,hA,hK,h,hε,hε',hf⟩,?_,
    fun x y hy => (hl x y hy).trans (mul_le_mul_of_nonneg_right hL' (cone_half.nonneg x))⟩
  filter_upwards [hd,eventually_gt_atTop 0] with r hr hp
  have h₁ := mul_le_mul_of_nonneg_left (hr m).1 (by linarith only [hA] : 0 ≤ A)
  rw [show (K:ℝ≥0)*r = dyadic r m by simp [K,dyadic]]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₀.le (angularWidth_pos hp).le]

namespace Descent

variable (g : Descent) {s T x z E B : ℝ}

theorem big : 2 ≤ (g.K:ℝ) := g.step.ratio
theorem pos : 0 < (g.K:ℝ) := by linarith only [g.big]
theorem one : 1 < (g.K:ℝ) := by linarith only [g.big]
theorem positive : 0 < g.K := by exact_mod_cast g.pos
theorem factor : 0 < g.A := by linarith only [g.step.factor]

theorem gap (hs : 0 < s) (hT : T = g.K*s) (hx : g.A*|x/T| ≤ 1/2)
    (h : (1-g.ε)*(bill (1/2) s z + bill (1/2) (T-s) (x-z)) ≤
      (1+g.ε)*bill (1/2) T x + E) :
    |z/s| ≤ g.A*|x/T| ∨ bill (1/2) s z ≤ 4*E := by
  rcases le_total |z/s| (g.A*|x/T|) with hz|hz
  · exact .inl hz
  exact .inr (by linarith only [h,g.step.gap hs hT hx hz])

theorem halve (hs : 0 < s) (hT : T = g.K*s) (hx : g.A*|x/T| ≤ 1/2)
    (h : (1-g.ε)*(bill (1/2) s z + bill (1/2) (T-s) (x-z)) ≤
      (1+g.ε)*bill (1/2) T x + E)
    (hp : bill (1/2) T x ≤ 2*B) (he : 4*E ≤ B) : bill (1/2) s z ≤ B := by
  rcases g.gap hs hT hx h with hz|hz
  · have h₀ := mul_le_mul_of_nonneg_left (g.slow _ _ hz) hs.le
    unfold bill at hp ⊢
    rw [hT] at h₀ hp
    linarith only [h₀,hp]
  exact hz.trans he

end Descent

end Shell

end Coordinates

end Response

end
end KPZ
