module

public import KPZ.ReferenceCompact.Delta
public import KPZ.Fields.Moments

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}

def scaled (X : ℝ) (v : Vertex) (z : Environment) := value v z / (2*X)

@[fun_prop] theorem continuous_scaled (X : ℝ) (v : Vertex) : Continuous (scaled X v) :=
  (continuous_arc _ _ _ _).div_const _

structure OnGrid (K X p C : ℝ) : Prop where
  single : ∀ v, Within K X v →
    eLpNorm (scaled X v) (ENNReal.ofReal p) field ≤ ENNReal.ofReal C
  diff : ∀ v w, Within K X v → Within K X w →
    eLpNorm (scaled X v - scaled X w) (ENNReal.ofReal p) field ≤
      ENNReal.ofReal (C * dist (grid X v) (grid X w)^(1/3:ℝ))

theorem within_grid (hK : 1 ≤ K) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, OnGrid K X p C := by
  have hk := margin_pos hK
  let B := 4*margin K+136
  have hb : 0 < B := by unfold B;linarith
  obtain ⟨C,hC,hh⟩ := Fields.norms_of_exponential (μ := field)
    (ENNReal.one_le_ofReal.mpr hp) ENNReal.ofReal_ne_top hb 3
  have he {f : Environment → ℝ} {d : ℝ} (hd : 0 < d) (hf : Measurable f)
      (h : ∀ u : ℝ, 1 ≤ u → Except field (136*exp (-u))
        (fun z => |f z| ≤ B*d*u^3)) :
      eLpNorm f (ENNReal.ofReal p) field ≤ ENNReal.ofReal (C*d) := by
    have ht : Response.NormBound field f (ENNReal.ofReal p) (C*d) := by
      apply hh hd hf
      intro u hu
      have hn := (h u hu).mono (mul_le_mul_of_nonneg_right
        (show 136 ≤ B by unfold B;linarith) (exp_pos _).le)
      simpa only [Comparison.Endpoint.Except,not_le,Real.rpow_ofNat] using hn
    have ha := ht.bound
    rw [← toReal_eLpNorm] at ha
    simpa only [ENNReal.ofReal_toReal ht.finite.eLpNorm_ne_top] using ENNReal.ofReal_le_ofReal ha
  refine ⟨C,hC,fun X => ⟨fun v hv => ?_,fun v w hv hw => ?_⟩⟩
  · have hx := zero_lt_one.trans_le hv.unit
    rw [← mul_one C]
    apply he zero_lt_one (continuous_scaled _ _).measurable
    intro u hu
    apply ((hv.bound hu).mono (mul_le_mul_of_nonneg_right
      (show (24:ℝ) ≤ 136 by norm_num) (exp_pos _).le)).imp
    intro z hz
    unfold scaled
    rw [abs_div,abs_of_pos (show 0 < 2*X by positivity),div_le_iff₀ (by positivity)]
    refine hz.trans ?_
    unfold B
    have hh := zero_lt_one.trans_le hu
    linarith only [show 0 ≤ margin K*u^3*X by positivity,show 0 ≤ u^3*X by positivity]
  have hx := zero_lt_one.trans_le hv.unit
  by_cases h₀ : dist (grid X v) (grid X w) = 0
  · have hw' := near_grid hx (show dist (grid X v) (grid X w) ≤ (0:ℝ)^3 by rw [h₀];norm_num)
      zero_le_one
    have ha := hw'.eq (by simp) (by simp)
    subst w
    simp
  have hd := lt_of_le_of_ne dist_nonneg (Ne.symm h₀)
  apply he (by positivity) ((continuous_scaled _ _).measurable.sub (continuous_scaled _ _).measurable)
  intro u hu
  apply (hv.increment hw hu).imp
  intro z hz
  simp only [Pi.sub_apply,scaled,← sub_div,abs_div,abs_of_pos (show 0 < 2*X by positivity)]
  rw [div_le_iff₀ (by positivity)]
  apply hz.trans
  let d := dist (grid X v) (grid X w)^(1/3:ℝ)
  have hd' : 0 ≤ d*u^3*X := by unfold d;have := zero_lt_one.trans_le hu;positivity
  unfold B
  linarith only [hd',mul_nonneg hk.le hd']

end
end KPZ.ReferenceCompact
