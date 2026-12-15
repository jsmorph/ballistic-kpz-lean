module

public import KPZ.Geodesics.Free.Weak
public import KPZ.Response.WeakCovariance

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

namespace Free

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}
  {η E : ℝ}

theorem seed_bound {ω : Slice} (ht : 0 < T) (hd : FiniteDepth ω 0)
    (hb : Shape.Block (1/2) (1/2) T C p r 0 ω) :
    |(seed 0 ω:ℝ)-speed*T| ≤ C*r^p*beta T := by
  obtain ⟨o,ho⟩ := seed_attained hd
  have hu := hb.2 0 (zero_mem_cell (cellSize_pos ht))
  have hl := (hu o).lower (by rw [ho]; exact WithBot.coe_ne_bot)
  have hh := (hu 0).upper (by simp)
  rw [sub_self,half.bill_zero] at hh
  rw [Q0] at hl hh
  rw [score0_eq ho] at hl
  apply abs_le.mpr
  constructor
  · linarith only [hh,score0_le_seed hd 0]
  · linarith only [hl,half.bill_nonneg T.coe_nonneg ((o:ℝ)-(0:ℤ))]

theorem best_bound (hh : Hypotheses) (hs : Scales W A B) :
    ∃ C p : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ∀ u : ℝ, 1 ≤ u →
      Except process (C*exp (-u)) (fun ρ => |best n (A n) ρ| ≤ C*B*u^p) := by
  obtain ⟨C,p,hC,_,hb⟩ := Shape.block hh half (half_pos zero_lt_one) (by norm_num)
  refine ⟨C,p,hC,?_⟩
  filter_upwards [hs.eventually] with n hn u hu
  have h₀ : (1:ℝ≥0) ≤ n := by exact_mod_cast hn.1.time
  have h₁ := zero_lt_one.trans_le hC
  have h₂ := zero_lt_one.trans_le hu
  apply ((hb n h₀ u hu 0).pull (law_start n)).eventually
  filter_upwards [(law_start n).quasiMeasurePreserving.ae (finite_depth n)] with ρ hd h
  have he := seed_bound (zero_lt_one.trans_le h₀) (hd 0) h
  rw [NNReal.coe_natCast] at he
  rw [best,abs_div,abs_of_pos hn.1.amplitude,div_le_iff₀ hn.1.amplitude]
  exact he.trans ((mul_le_mul_of_nonneg_left hn.1.lower (by positivity : 0 ≤ C*u^p)).trans_eq
    (by ring))

theorem even_bound (hh : Hypotheses) (hs : Scales W A B) (m : ℕ) :
    ∃ R : ℝ, ∀ᶠ n in atTop, Integrable (fun ω => (flat n (A n) ω ^ m)^2) (clocks n) ∧
      (∫ ω, (flat n (A n) ω ^ m)^2 ∂clocks n) ≤ R := by
  obtain ⟨C,p,hC,h⟩ := best_bound hh hs
  have hc := zero_lt_one.trans_le hC
  have hb := zero_lt_one.trans_le hs.factor
  let D := C+(C*B)^m
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨R,hR,hr⟩ := norms_of_exponential (μ := process)
    (by norm_num : (1:ℝ≥0∞) ≤ 2) (by finiteness) hD (p*m)
  refine ⟨(R*1)^2,?_⟩
  filter_upwards [h] with n hn
  constructor
  · have hi := fluctuation_integrable (fun _ => A n) n (m*2)
    simp only [fluctuation,NNReal.coe_natCast,pow_mul] at hi
    exact hi
  rw [integral_best (f := fun x => (x^m)^2) (by fun_prop)]
  have hu : Response.NormBound process (fun ρ => best n (A n) ρ ^m) 2 (R*1) := by
    apply hr zero_lt_one (by fun_prop)
    intro u hu
    have h₀ := zero_lt_one.trans_le hu
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show C ≤ D from le_add_of_nonneg_right (by positivity)) (exp_pos (-u)).le)
    apply le_trans _ (hn u hu)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ρ hρ h₁
    change D * 1 * u ^ (p*m) < |best n (A n) ρ ^ m| at hρ
    apply hρ.not_ge
    rw [abs_pow,mul_one,Real.rpow_mul_natCast h₀.le]
    refine (pow_le_pow_left₀ (abs_nonneg _) h₁ m).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc.le) (by positivity)
  exact hu.square_integral.2

theorem moments (hh : Hypotheses) (hs : Scales W A B)
    (hk : Tendsto k atTop atTop)
    (hw : TendstoInDistribution (fun j => flat (k j) (A (k j))) atTop maximum
      (fun j => clocks (k j)) (ν : Measure Passage)) (m : ℕ) :
    Integrable (fun F => maximum F ^m) (ν : Measure Passage) ∧
      Tendsto (fun j => ∫ ω, flat (k j) (A (k j)) ω ^m ∂clocks (k j))
        atTop (𝓝 (∫ F, maximum F ^m ∂(ν : Measure Passage))) := by
  obtain ⟨R,hR⟩ := even_bound hh hs m
  have ht := hw.continuous_comp (g := fun x => x^m) (by fun_prop)
  have hi := (weak_second_moment ht (hk.eventually hR)).1
  exact ⟨((memLp_two_iff_integrable_sq ht.aemeasurable_limit.aestronglyMeasurable).mpr
    hi).integrable (by norm_num),weak_mean ht (hk.eventually hR)⟩

end Free

end
end KPZ.Geodesics
