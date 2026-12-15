module

public import KPZ.Flat.Conditional
public import KPZ.Jump.Pairing

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

open Jump (character)

abbrev Observation := Line × ℝ

def readPair (w : Observation) : Option ℚ → ℝ
  | none => w.2
  | some q => w.1 q

theorem readPair_embedding : MeasurableEmbedding readPair := by
  have hm : Measurable readPair := by
    refine Measurable.of_eval fun q => ?_
    cases q with
    | none => exact measurable_snd
    | some x => exact (ContinuousMap.measurable_eval _).comp measurable_fst
  refine hm.measurableEmbedding fun f g he => Prod.ext ?_ (congrFun he none)
  exact readLine_embedding.injective (funext fun q => congrFun he (some q))

def probe {m : ℕ} (l : ℝ) (β z : Fin m → ℝ) (w : Observation) :=
  character l β w.2 (fun i => w.1 (z i))

@[fun_prop] theorem continuous_probe {m : ℕ} (l : ℝ) (β z : Fin m → ℝ) :
    Continuous (probe l β z) :=
  (Jump.continuous_character l β).comp (continuous_snd.prodMk
    (continuous_pi fun i => (continuous_eval_const (z i)).comp continuous_fst))

theorem decompose {s : Finset (Option ℚ)} (L : StrongDual ℝ (s → ℝ)) :
    ∃ (m : ℕ) (l : ℝ) (β z : Fin m → ℝ), ∀ w : Observation,
      phase (L (s.restrict (readPair w))) = probe l β z w := by
  classical
  let e := Fintype.equivFin s
  let v (i j : s) : ℝ := if i = j then 1 else 0
  have hv (g : s → ℝ) : g = ∑ i, g i • v i := by
    ext i
    simp [Finset.sum_apply,v]
  let t (i : s) := L (v i)
  let c : Option ℚ → ℝ
    | none => 1
    | some _ => 0
  let b (i : s) := (1-c i.val)*t i
  let z (i : s) : ℝ := (i.val.getD 0:ℚ)
  refine ⟨Fintype.card s,∑ i, c i.val*t i,b ∘ e.symm,z ∘ e.symm,fun w => ?_⟩
  have hl (g : s → ℝ) : L g = ∑ i, g i*t i := by
    conv => lhs; rw [hv g]
    simp only [map_sum,map_smul,smul_eq_mul,t]
  have he : (∑ j, (b ∘ e.symm) j * w.1 ((z ∘ e.symm) j)) = ∑ i, b i*w.1 (z i) :=
    e.symm.sum_comp (fun i => b i*w.1 (z i))
  unfold probe character phase
  rw [he,hl,Finset.sum_mul,← Finset.sum_add_distrib]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  change readPair w i.val * t i = c i.val*t i*w.2 + _
  dsimp only [b,z]
  cases hi : i.val <;> simp [readPair,c,Option.getD] <;> ring

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time} {m : ℕ}

def statistic (σ : LineLaw) (P : FieldLaw) (τ : Time) (l : ℝ) (β z : Fin m → ℝ) :=
  ∫ w, character l β (Profiles.evolve τ w 0) (fun i => w.1 (z i))
    ∂(σ.prod P : Measure Pair)

theorem statistic_eq (σ : LineLaw) (P : FieldLaw) (τ : Time) (l : ℝ) (β z : Fin m → ℝ) :
    statistic σ P τ l β z =
      ∫ w, probe l β z w ∂(σ.prod P : Measure Pair).map (joint τ) := by
  rw [integral_map (measurable_joint τ).aemeasurable (by fun_prop)]
  rfl

def Pinned (σ : LineLaw) := ∀ᵐ f ∂(σ : Measure Line), f 0 = 0

def Tests (σ : LineLaw) (P Q : FieldLaw) (τ : Time) :=
  ∀ {m : ℕ} (l : ℝ) (β z : Fin m → ℝ), l + ∑ i, β i = 0 →
    statistic σ P τ l β z = statistic σ Q τ l β z

theorem balanced (hp : Pinned σ) (P : FieldLaw) (τ : Time) (l : ℝ) (β z : Fin m → ℝ) :
    statistic σ P τ l β z =
      statistic σ P τ l (Fin.cons (-(l + ∑ i, β i)) β) (Fin.cons 0 z) := by
  unfold statistic
  apply integral_congr_ae
  rw [ProbabilityMeasure.toMeasure_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with w hw
  change w.1 0 = 0 at hw
  simp [character,Fin.sum_univ_succ,hw]

theorem Tests.agreement (h : Tests σ P Q τ) (hp : Pinned σ) : Agreement σ P Q τ := by
  refine ⟨(measurable_joint τ).aemeasurable,(measurable_joint τ).aemeasurable,
    determine readPair_embedding ?_⟩
  intro s L
  obtain ⟨k,l,b,z,he⟩ := decompose L
  simp_rw [he]
  rw [← statistic_eq,← statistic_eq,balanced hp P,balanced hp Q]
  apply h
  simp [Fin.sum_univ_succ]

end
end KPZ.Flat
