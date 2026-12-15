module

public import KPZ.Schur.Integrate
public import KPZ.Triangle.Rows
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

namespace KPZ.Schur

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set Matrix Triangle
variable {n m : ℕ} {u : ℝ} {f : Fin n → ℝ → ℝ} {x : Row n}

def permute (σ : Equiv.Perm (Fin n)) : Row n ≃ᵐ Row n :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ

theorem permute_symm (σ : Equiv.Perm (Fin n)) (x : Row n) :
    (permute σ).symm x = x ∘ σ := by
  funext i
  exact (MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ => ℝ)
    ((permute σ).symm x) i).symm.trans (congrFun ((permute σ).apply_symm_apply x) (σ i))

theorem permute_apply (σ : Equiv.Perm (Fin n)) (x : Row n) :
    permute σ x = x ∘ σ.symm := by
  funext i
  change _ = x (σ.symm i)
  have he := MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ => ℝ) x (σ.symm i)
  rw [Equiv.apply_symm_apply] at he
  exact he

theorem permute_preserving (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permute σ) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => ℝ) _

def chamber (u : ℝ) (σ : Equiv.Perm (Fin n)) :=
  (permute σ).symm ⁻¹' Ordered n u

theorem chamber_iff (σ : Equiv.Perm (Fin n)) :
    x ∈ chamber u σ ↔ Monotone (x ∘ σ) ∧ ∀ i, x i ∈ Icc 0 u := by
  rw [chamber,mem_preimage,permute_symm,Ordered,mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun h i => ?_,fun h i => h _⟩
  simpa using h (σ.symm i)

theorem sorted_sum {g : Row n → ℝ} (hz : ∀ x, ¬Function.Injective x → g x = 0)
    (u : ℝ) (x : Row n) :
    (univ.pi fun _ => Icc 0 u).indicator g x = ∑ σ, (chamber u σ).indicator g x := by
  classical
  by_cases hx : Function.Injective x
  · rw [Finset.sum_eq_single_of_mem (Tuple.sort x) (Finset.mem_univ _)]
    · have he : x ∈ chamber u (Tuple.sort x) ↔ x ∈ univ.pi fun _ => Icc 0 u := by
        rw [chamber_iff,mem_univ_pi,and_iff_right (Tuple.monotone_sort _)]
      by_cases h : x ∈ chamber u (Tuple.sort x)
      · rw [indicator_of_mem h,indicator_of_mem (he.mp h)]
      rw [indicator_of_notMem h,indicator_of_notMem (mt he.mpr h)]
    intro σ _ hσ
    apply indicator_of_notMem
    intro h
    have he := Tuple.comp_sort_eq_comp_iff_monotone.mpr ((chamber_iff _).mp h).1
    exact hσ (Equiv.ext fun i => hx (congrFun he i))
  simp [indicator,hz x hx]

theorem sorted_integral {g : Row n → ℝ} (hg : Continuous g)
    (hz : ∀ x, ¬Function.Injective x → g x = 0) (u : ℝ) :
    (∫ x in univ.pi fun _ => Icc 0 u, g x) =
      ∑ σ : Equiv.Perm (Fin n), ∫ x in Ordered n u, g (permute σ x) := by
  have ho := measurable_ordered n u
  have hi : IntegrableOn g (Icc 0 (fun _ => u)) :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  have hm (σ : Equiv.Perm (Fin n)) : MeasurableSet (chamber u σ) := (permute σ).symm.measurable ho
  have h (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) :
      Integrable ((chamber u σ).indicator g) := by
    rw [integrable_indicator_iff (hm σ)]
    refine hi.mono_set fun x hx => ?_
    have he := ((chamber_iff σ).mp hx).2
    exact ⟨fun i => (he i).1,fun i => (he i).2⟩
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
  simp_rw [sorted_sum hz]
  rw [integral_finsetSum _ h]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← (permute_preserving σ).integral_comp',← integral_indicator ho]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  by_cases hx : x ∈ Ordered n u
  · have hc : permute σ x ∈ chamber u σ := by rwa [chamber,mem_preimage,
      MeasurableEquiv.symm_apply_apply]
    rw [indicator_of_mem hc,indicator_of_mem hx]
  have hc : permute σ x ∉ chamber u σ := by rwa [chamber,mem_preimage,
    MeasurableEquiv.symm_apply_apply]
  rw [indicator_of_notMem hc,indicator_of_notMem hx]

end
end KPZ.Schur
