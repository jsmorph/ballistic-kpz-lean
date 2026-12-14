module

public import KPZ.Activation.Harris

@[expose] public section

namespace KPZ.Activation

open MeasureTheory ProbabilityTheory Set Penalty Road Local
open scoped Classical
noncomputable section

variable {Λ : ℕ} {S T : Set Point} {F G : Inputs → ℝ} {i : Point}


variable {q : ℝ}

def gate (Λ : ℕ) (S : Set Point) (F G : Inputs → ℝ) (q : ℝ) (ω : Inputs) : ℝ :=
  if q ≤ avg Λ S F ω ∧ avg Λ S (F*G) ω = avg Λ S F ω then 1 else 0

def opportunity (Λ : ℕ) (S : Set Point) (F G : Inputs → ℝ) (q : ℝ) :=
  gate Λ S F G q * (1-G)

theorem unit_gate (hf : UnitTest F) (hg : UnitTest G) (Λ : ℕ) (S : Set Point) (q : ℝ) :
    UnitTest (gate Λ S F G q) := by
  have hm := (hf.avg Λ S).meas
  refine ⟨Measurable.ite ((measurableSet_le measurable_const hm).inter
    (measurableSet_eq_fun (((hf.mul hg).avg Λ S).meas) hm)) measurable_const measurable_const,?_⟩
  intro ω
  unfold gate
  split <;> simp

theorem unit_opportunity (hf : UnitTest F) (hg : UnitTest G) (Λ : ℕ) (S : Set Point) (q : ℝ) :
    UnitTest (opportunity Λ S F G q) :=
  (unit_gate hf hg Λ S q).mul hg.flip

theorem opportunity_eq_one {ω : Inputs} (hG : G ω = 0) (hp : q ≤ avg Λ S F ω)
    (h : ∀ η, F (resample S ω η) ≠ 0 → G (resample S ω η) = 1) :
    opportunity Λ S F G q ω = 1 := by
  have he : avg Λ S (F*G) ω = avg Λ S F ω := by
    rw [avg_def,avg_def]
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [Pi.mul_apply]
    by_cases he : F (resample S ω η) = 0
    · simp [he]
    simp [h η he]
  simp [opportunity,gate,hp,he,hG]

theorem gate_exterior (Λ : ℕ) (S : Set Point) (F G : Inputs → ℝ) (q : ℝ) :
    Uses Sᶜ (gate Λ S F G q) := by
  intro ω η he
  simp only [gate,exterior Λ S F ω η he,exterior Λ S (F*G) ω η he]

theorem avg_flip (hf : UnitTest F) (Λ : ℕ) (S : Set Point) :
    avg Λ S (1-F) = 1 - avg Λ S F := by
  funext ω
  simp only [avg_def,Pi.sub_apply,Pi.one_apply]
  have hi : Integrable (fun η => F (resample S ω η)) (inputs Λ) :=
    (hf.comp (measurable_resample S ω)).int Λ
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]

theorem avg_opportunity_le (hf : UnitTest F) (hg : UnitTest G) (hs : S.Finite)
    (hu : Increasing S F) (hv : Increasing S G) (Λ : ℕ) (ω : Inputs) (q : ℝ) :
    q * avg Λ S (opportunity Λ S F G q) ω ≤
      avg Λ S (F*G) ω - avg Λ S F ω * avg Λ S G ω := by
  rw [opportunity,avg_mul (gate_exterior Λ S F G q),avg_flip hg,
    Pi.mul_apply,Pi.sub_apply,Pi.one_apply,gate]
  split
  next h =>
    rw [one_mul,h.2,← mul_one_sub]
    exact mul_le_mul_of_nonneg_right h.1 (sub_nonneg.mpr ((hg.avg Λ S).bounds ω).2)
  rw [zero_mul,mul_zero]
  exact sub_nonneg.mpr (harris hf hg hs hu hv Λ ω)

def centered (Λ : ℕ) (S : Set Point) (F : Inputs → ℝ) := F - avg Λ S F

theorem centered_lp (hf : UnitTest F) (Λ : ℕ) (S : Set Point) :
    MemLp (centered Λ S F) 2 (inputs Λ) :=
  (hf.lp Λ).sub ((hf.avg Λ S).lp Λ)

theorem centered_covariance (hf : UnitTest F) (hg : UnitTest G) (Λ : ℕ) (S : Set Point) :
    cov[centered Λ S F,G; inputs Λ] =
      ∫ ω, avg Λ S (F*G) ω - avg Λ S F ω * avg Λ S G ω ∂inputs Λ := by
  have hp := hf.avg Λ S
  change _ = ∫ ω, avg Λ S (F*G) ω - (avg Λ S F * avg Λ S G) ω ∂inputs Λ
  rw [centered,covariance_sub_left (hf.lp Λ) (hp.lp Λ) (hg.lp Λ),
    covariance_eq_sub (hf.lp Λ) (hg.lp Λ),covariance_eq_sub (hp.lp Λ) (hg.lp Λ),
    hf.integral_avg,integral_sub (((hf.mul hg).avg Λ S).int Λ) ((hp.mul (hg.avg Λ S)).int Λ),
    (hf.mul hg).integral_avg]
  have he := ((hp.mul hg).integral_avg Λ S)
  rw [avg_mul (exterior Λ S F)] at he
  rw [← he]
  simp only [Pi.mul_apply]
  ring

theorem opportunity_le (hf : UnitTest F) (hg : UnitTest G) (hs : S.Finite)
    (hu : Increasing S F) (hv : Increasing S G) (Λ : ℕ) (q : ℝ) :
    q * (∫ ω, opportunity Λ S F G q ω ∂inputs Λ) ≤ cov[centered Λ S F,G; inputs Λ] := by
  have ho := unit_opportunity hf hg Λ S q
  rw [centered_covariance hf hg,← ho.integral_avg Λ S,← integral_const_mul]
  exact integral_mono (((ho.avg Λ S).int Λ).const_mul q)
    ((((hf.mul hg).avg Λ S).int Λ).sub (((hf.avg Λ S).mul (hg.avg Λ S)).int Λ))
    fun ω => avg_opportunity_le hf hg hs hu hv Λ ω q

end
end KPZ.Activation
