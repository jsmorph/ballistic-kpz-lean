module

public import KPZ.Activation.Average

@[expose] public section

namespace KPZ.Activation

open MeasureTheory ProbabilityTheory Set Penalty Road Local
open scoped Classical
noncomputable section

variable {Λ : ℕ} {S T : Set Point} {F G : Inputs → ℝ} {i : Point}


def Increasing (S : Set Point) (F : Inputs → ℝ) : Prop :=
  ∀ i ∈ S, ∀ ω η, (∀ j, j ≠ i → Agree ω η j) → bit i ω ≤ bit i η → F ω ≤ F η

theorem Increasing.mono (h : Increasing S F) (ht : T ⊆ S) : Increasing T F :=
  fun i hi => h i (ht hi)

theorem Increasing.avg (h : Increasing S F) (hf : UnitTest F) (Λ : ℕ) (T : Set Point) :
    Increasing S (Activation.avg Λ T F) := by
  intro i hi ω η he hb
  rw [avg_def,avg_def]
  refine integral_mono ((hf.comp (measurable_resample T ω)).int Λ)
    ((hf.comp (measurable_resample T η)).int Λ) fun ξ => h i hi _ _ ?_ ?_
  · intro p hp
    by_cases ht : p ∈ T
    · simp [Agree,resample,fill_eq,ht]
    simpa [Agree,resample,fill_eq,ht] using he p hp
  · by_cases ht : i ∈ T
    · simp [bit,resample,fill_eq,ht]
    simpa [bit,resample,fill_eq,ht] using hb

theorem paired (hf : UnitTest F) (hg : UnitTest G)
    (hp : ∀ ω η, F ω * G η + F η * G ω ≤ F ω * G ω + F η * G η) (Λ : ℕ) :
    (∫ ω, F ω ∂inputs Λ) * (∫ ω, G ω ∂inputs Λ) ≤ ∫ ω, F ω * G ω ∂inputs Λ := by
  have hfg : Integrable (fun ω => F ω * G ω) (inputs Λ) := (hf.mul hg).int Λ
  have first (x : Inputs) : F x * (∫ y, G y ∂inputs Λ) + (∫ y, F y ∂inputs Λ) * G x ≤
      F x * G x + ∫ y, F y * G y ∂inputs Λ := by
    have ha := integral_mono (((hg.int Λ).const_mul (F x)).add ((hf.int Λ).mul_const (G x)))
      ((integrable_const (F x * G x)).add hfg) (hp x)
    simp only [Pi.add_apply] at ha
    rw [integral_add ((hg.int Λ).const_mul _) ((hf.int Λ).mul_const _),
      integral_const_mul,integral_mul_const,integral_add (integrable_const _) hfg,
      integral_const,probReal_univ,one_smul] at ha
    exact ha
  have ha := integral_mono (((hf.int Λ).mul_const _).add ((hg.int Λ).const_mul _))
    (hfg.add (integrable_const _)) first
  simp only [Pi.add_apply] at ha
  rw [integral_add ((hf.int Λ).mul_const _) ((hg.int Λ).const_mul _),
    integral_mul_const,integral_const_mul,integral_add hfg (integrable_const _),
    integral_const,probReal_univ,one_smul] at ha
  linarith only [ha]

theorem harris_one (hf : UnitTest F) (hg : UnitTest G) (hi : i ∈ S)
    (hu : Increasing S F) (hv : Increasing S G) (Λ : ℕ) (ω : Inputs) :
    avg Λ {i} F ω * avg Λ {i} G ω ≤ avg Λ {i} (F*G) ω := by
  refine paired (hf.comp (measurable_resample {i} ω)) (hg.comp (measurable_resample {i} ω))
    (fun x y => ?_) Λ
  let z := resample {i} ω
  have h (x y : Inputs) (p : Point) (hp : p ≠ i) : Agree (z x) (z y) p := by
    simp [z,Agree,resample,fill_eq,hp]
  change F (z x) * G (z y) + F (z y) * G (z x) ≤ F (z x) * G (z x) + F (z y) * G (z y)
  have hpos (x y : Inputs) (hl : bit i (z x) ≤ bit i (z y)) :=
    mul_nonneg (sub_nonneg.mpr (hu i hi _ _ (h x y) hl))
      (sub_nonneg.mpr (hv i hi _ _ (h x y) hl))
  rcases le_total (bit i (z x)) (bit i (z y)) with he|he
  · linarith only [hpos x y he]
  · linarith only [hpos y x he]

theorem harris (hf : UnitTest F) (hg : UnitTest G) (hs : S.Finite)
    (hu : Increasing S F) (hv : Increasing S G) (Λ : ℕ) (ω : Inputs) :
    avg Λ S F ω * avg Λ S G ω ≤ avg Λ S (F*G) ω := by
  induction S, hs using Set.Finite.induction_on generalizing ω with
  | empty => simp only [avg_empty,Pi.mul_apply,le_refl]
  | @insert i S hi hs ih =>
    have he : insert i S = {i} ∪ S := by ext; simp
    have ih' := ih (hu.mono (subset_insert i S)) (hv.mono (subset_insert i S))
    rw [he,avg_union hf,avg_union hg,avg_union (hf.mul hg)]
    refine (harris_one (hf.avg Λ S) (hg.avg Λ S) (mem_insert i S) (hu.avg hf Λ S)
      (hv.avg hg Λ S) Λ ω).trans ?_
    have hm := measurable_resample {i} ω
    exact integral_mono ((((hf.avg Λ S).mul (hg.avg Λ S)).comp hm).int Λ)
      ((((hf.mul hg).avg Λ S).comp hm).int Λ) fun _ => ih' _

end
end KPZ.Activation
