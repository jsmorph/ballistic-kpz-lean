module

public import KPZ.Local.Projection
public import KPZ.Road.Influence

@[expose] public section

namespace KPZ.Activation

open MeasureTheory ProbabilityTheory Set Penalty Road Local
open scoped Classical
noncomputable section

variable {Λ : ℕ} {S T : Set Point} {F G : Inputs → ℝ} {i : Point}

structure UnitTest (F : Inputs → ℝ) : Prop where
  meas : Measurable F
  bounds : ∀ ω, F ω ∈ Icc (0:ℝ) 1

theorem UnitTest.lp (h : UnitTest F) (Λ : ℕ) : MemLp F 2 (inputs Λ) :=
  bounded_lp Λ h.meas h.bounds

theorem UnitTest.int (h : UnitTest F) (Λ : ℕ) : Integrable F (inputs Λ) :=
  (h.lp Λ).integrable (by norm_num)

theorem UnitTest.regular (h : UnitTest F) (Λ : ℕ) : Local.Regular Λ F :=
  ⟨h.meas,h.int Λ⟩

theorem UnitTest.mul (h : UnitTest F) (k : UnitTest G) : UnitTest (F*G) :=
  ⟨h.meas.mul k.meas,fun ω => ⟨mul_nonneg (h.bounds ω).1 (k.bounds ω).1,
    (mul_le_of_le_one_right (h.bounds ω).1 (k.bounds ω).2).trans (h.bounds ω).2⟩⟩

theorem UnitTest.comp (h : UnitTest F) {g : Inputs → Inputs} (hg : Measurable g) :
    UnitTest (F ∘ g) :=
  ⟨h.meas.comp hg,fun _ => h.bounds _⟩

theorem UnitTest.flip (h : UnitTest F) : UnitTest (1-F) := by
  refine ⟨measurable_const.sub h.meas,?_⟩
  intro ω
  exact ⟨sub_nonneg.mpr (h.bounds ω).2,sub_le_self _ (h.bounds ω).1⟩

def resample (S : Set Point) (ω η : Inputs) := fill Sᶜ ω η

def avg (Λ : ℕ) (S : Set Point) (F : Inputs → ℝ) := project Λ Sᶜ F

theorem measurable_resample (S : Set Point) (ω : Inputs) :
    Measurable (resample S ω) :=
  (fill_law 1 Sᶜ).measurable.comp (measurable_const.prodMk measurable_id)

theorem avg_def (Λ : ℕ) (S : Set Point) (F : Inputs → ℝ) (ω : Inputs) :
    avg Λ S F ω = ∫ η, F (resample S ω η) ∂inputs Λ := rfl

theorem UnitTest.avg (h : UnitTest F) (Λ : ℕ) (S : Set Point) :
    UnitTest (Activation.avg Λ S F) := by
  refine ⟨project_measurable _ _ h.meas,?_⟩
  intro ω
  rw [avg_def]
  refine ⟨integral_nonneg (fun _ => (h.bounds _).1),?_⟩
  have hi : Integrable (fun η => F (resample S ω η)) (inputs Λ) :=
    (h.comp (measurable_resample S ω)).int Λ
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono hi (integrable_const (1:ℝ)) (fun _ => (h.bounds _).2)

theorem UnitTest.integral_avg (h : UnitTest F) (Λ : ℕ) (S : Set Point) :
    (∫ ω, Activation.avg Λ S F ω ∂inputs Λ) = ∫ ω, F ω ∂inputs Λ :=
  (h.regular Λ).integral_project Sᶜ

theorem exterior (Λ : ℕ) (S : Set Point) (F : Inputs → ℝ) : Uses Sᶜ (avg Λ S F) :=
  project_uses Λ _ _

theorem avg_empty (Λ : ℕ) (F : Inputs → ℝ) : avg Λ ∅ F = F := by
  funext ω
  have e (η : Inputs) : resample ∅ ω η = ω := by simp [resample,fill_eq]
  simp [avg_def,e]

theorem avg_uses (h : Uses T F) (Λ : ℕ) (S : Set Point) : Uses T (avg Λ S F) := by
  intro ω ξ he
  rw [avg_def,avg_def]
  refine integral_congr_ae (ae_of_all _ fun η => h _ _ fun p hp => ?_)
  by_cases hs : p ∈ S
  · simp [Agree,resample,fill_eq,hs]
  simpa [Agree,resample,fill_eq,hs] using he p hp

theorem avg_mul (h : Uses Sᶜ F) (G : Inputs → ℝ) (Λ : ℕ) :
    avg Λ S (F*G) = F * avg Λ S G := by
  funext ω
  simp only [avg_def,resample,Pi.mul_apply,h.fill,integral_const_mul]

theorem resample_union (S T : Set Point) (ω ξ η : Inputs) :
    resample T (resample S ω ξ) η = resample (S ∪ T) ω (fill Tᶜ ξ η) := by
  simp only [resample,fill_eq,mem_compl_iff,mem_union]
  refine Prod.ext ?_ ?_
  · funext j x
    by_cases h : (j,x) ∈ T <;> simp [h]
  · funext p
    by_cases h : p ∈ T <;> simp [h]

theorem avg_union (h : UnitTest F) (Λ : ℕ) (S T : Set Point) :
    avg Λ (S ∪ T) F = avg Λ S (avg Λ T F) := by
  funext ω
  have g := (h.comp (measurable_resample (S ∪ T) ω)).regular Λ
  change (∫ η, (F ∘ resample (S ∪ T) ω) η ∂inputs Λ) = _
  rw [← integral_preserving (fill_law Λ Tᶜ) g.meas]
  refine (integral_prod _ (g.filled Tᶜ)).trans ?_
  simp only [Function.comp_apply,avg_def,resample_union]

end
end KPZ.Activation
