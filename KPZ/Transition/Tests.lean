module

public import KPZ.Transition.Agreement
public import KPZ.Jump.Vector

@[expose] public section

namespace KPZ.Transition

open MeasureTheory ProbabilityTheory Filter Topology
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
open Flat (Images along phase)
open Jump (vectorCharacter)
noncomputable section

variable {n m : ℕ} {σ : LineLaw} {P Q : FieldLaw} {t : Time}

def probe (α x : Fin n → ℝ) (β z : Fin m → ℝ) (W : ℝ) (w : Images) :=
  vectorCharacter α β (fun j => w.2 (x j)) (fun i => w.1 (z i+W))

@[fun_prop] theorem continuous_probe (α x : Fin n → ℝ) (β z : Fin m → ℝ) (W : ℝ) :
    Continuous (probe α x β z W) :=
  (Jump.continuous_vectorCharacter α β).comp
    ((continuous_pi fun j => (continuous_eval_const (x j)).comp continuous_snd).prodMk
      (continuous_pi fun i => (continuous_eval_const (z i+W)).comp continuous_fst))

private def coordinate (w : Images) (i : Bool × ℚ) :=
  if i.1 then w.2 i.2 else w.1 i.2

private theorem embedding : MeasurableEmbedding coordinate := by
  have hm : Measurable coordinate := by
    apply Measurable.of_eval
    rintro ⟨b,q⟩
    cases b <;> simp only [coordinate] <;> fun_prop
  refine hm.measurableEmbedding fun f g he => Prod.ext ?_ ?_
  · exact Flat.readLine_embedding.injective (funext fun q => congrFun he (false,q))
  exact Flat.readLine_embedding.injective (funext fun q => congrFun he (true,q))

private theorem decompose {s : Finset (Bool × ℚ)} (L : StrongDual ℝ (s → ℝ)) :
    ∃ (k : ℕ) (α β x : Fin k → ℝ), ∀ w : Images,
      phase (L (s.restrict (coordinate w))) = probe α x β x 0 w := by
  classical
  let e := Fintype.equivFin s
  let v (i j : s) : ℝ := if i = j then 1 else 0
  have hv (g : s → ℝ) : g = ∑ i, g i • v i := by
    ext i
    simp [Finset.sum_apply,v]
  let a (i : s) := if i.val.1 then L (v i) else 0
  let b (i : s) := if i.val.1 then 0 else L (v i)
  let x (i : s) := (i.val.2:ℝ)
  refine ⟨Fintype.card s,a ∘ e.symm,b ∘ e.symm,x ∘ e.symm,fun w => ?_⟩
  have hl (g : s → ℝ) : L g = ∑ i, g i * L (v i) := by
    conv => lhs; rw [hv g]
    simp only [map_sum,map_smul,smul_eq_mul]
  simp only [probe,vectorCharacter,phase,Function.comp_apply,add_zero]
  rw [hl,← Finset.sum_add_distrib,e.symm.sum_comp (fun i => a i*w.2 (x i)+b i*w.1 (x i))]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  change coordinate w i.val * L (v i) = _
  cases hi : i.val.1 <;> simp [coordinate,a,b,x,hi,mul_comm]

def statistic (σ : LineLaw) (P : FieldLaw) (t : Time) (α x : Fin n → ℝ) (β z : Fin m → ℝ) :=
  ∫ w, probe α x β z 0 (along t w) ∂(σ.prod P : Measure Pair)

def Tests (σ : LineLaw) (P Q : FieldLaw) (t : Time) :=
  ∀ {n m : ℕ} (α x : Fin n → ℝ) (β z : Fin m → ℝ), (∑ j, α j) + ∑ i, β i = 0 →
    statistic σ P t α x β z = statistic σ Q t α x β z

private theorem balance (hp : Flat.Pinned σ) (P : FieldLaw) (t : Time)
    (α x : Fin n → ℝ) (β z : Fin m → ℝ) :
    statistic σ P t α x β z =
      statistic σ P t α x (Fin.cons (-((∑ j, α j) + ∑ i, β i)) β) (Fin.cons 0 z) := by
  unfold statistic
  apply integral_congr_ae
  rw [ProbabilityMeasure.toMeasure_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with w hw
  change w.1 0 = 0 at hw
  simp [probe,along,vectorCharacter,Fin.sum_univ_succ,hw]

theorem Tests.agreement (h : Tests σ P Q t) (hp : Flat.Pinned σ) : Agreement σ P Q t := by
  have hm := Flat.measurable_along t
  refine ⟨hm.aemeasurable,hm.aemeasurable,Flat.determine embedding ?_⟩
  intro s L
  obtain ⟨k,α,β,x,he⟩ := decompose L
  simp_rw [he]
  rw [integral_map hm.aemeasurable (by fun_prop),integral_map hm.aemeasurable (by fun_prop)]
  change statistic σ P t α x β x = statistic σ Q t α x β x
  rw [balance hp P,balance hp Q]
  apply h
  simp [Fin.sum_univ_succ]

end
end KPZ.Transition
