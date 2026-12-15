module

public import KPZ.Jump.Average.Mixed
public import KPZ.Jump.Average.Base
public import KPZ.Jump.Average.Marginal

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

namespace Average

open Fixed

variable {P Q₀ : FieldLaw} {ρ : ProbabilityMeasure ℝ} {μ μ' : Measure Duo}
    {S T₀ : Set ℝ} {θ : Params}

def joint (M δ x z : ℝ) (s t : Time) :=
  {w : Sample | Twin M δ x t s 0 (z+w.1) (w.2.1.1,w.2.2)}

theorem measurable_joint (M δ x z : ℝ) (s t : Time) : MeasurableSet (joint M δ x z s t) :=
  (closed_twin continuous_const (continuous_const.add continuous_fst)
    (continuous_snd.fst.fst.prodMk continuous_snd.snd) M δ x t s).measurableSet

theorem base_twin (h : Brownian.Law σ 2) (ρ : ProbabilityMeasure ℝ)
    (P Q : FieldLaw) (τ s t : Time) (M δ x z : ℝ) :
    (law ρ (base σ Q τ M) P Q).real (joint M δ x z s t) ≤
      chance σ P M δ x t 0 * avgChance σ Q ρ M δ x s z := by
  let μ := (ρ : Measure ℝ).prod ((σ.prod Q).prod (Q.prod P) : Measure Triple)
  let H := Prod.map (id : ℝ → ℝ) (input τ M)
  have hl : MeasurePreserving H μ (law ρ (base σ Q τ M) P Q) :=
    (MeasurePreserving.id _).prod (input_law σ Q P Q τ M)
  let G (w : ℝ × Triple) : ℝ × Inputs := (w.1,w.2.1.1,w.2.2)
  have hr : MeasurePreserving G μ (ρ.prod (σ.prod (Q.prod P))) :=
    (MeasurePreserving.id _).prod (measurePreserving_fst.prod (MeasurePreserving.id _))
  let E := {w : ℝ × Inputs | Twin M δ x t s 0 (z+w.1) w.2}
  have he : H ⁻¹' joint M δ x z s t = G ⁻¹' E := by
    ext w
    exact twin_rebase M δ x 0 (z+w.1) (w.2.1.1 (-M-2)) t s w.2.1.1 w.2.2.1 w.2.2.2
  have hm : MeasurableSet E := (closed_twin continuous_const
    (continuous_const.add continuous_fst) continuous_snd M δ x t s).measurableSet
  rw [← hl.measureReal_preimage (measurable_joint _ _ _ _ _ _).nullMeasurableSet,
    he,hr.measureReal_preimage hm.nullMeasurableSet]
  exact twin_averaged h P Q ρ M δ x 0 z t s

variable [IsProbabilityMeasure μ]

theorem marginal_twin (h : Brownian.Law σ 2)
    (hm : Marginal μ (base σ Q₀ τ M) univ T₀ ε)
    (ρ : ProbabilityMeasure ℝ) (P : FieldLaw) (s t : Time) (δ x z : ℝ) :
    (law ρ μ P Q₀).real (joint M δ x z s t) ≤
      chance σ P M δ x t 0 * avgChance σ Q₀ ρ M δ x s z + ε := by
  have hs := measurable_joint M δ x z s t
  have hi := real_marginal hm ρ P Q₀ (indicator_test hs) (by
    intro W Z v w hv _
    have he : v.1 = w.1 := ContinuousMap.ext (fun x => hv (mem_univ x))
    have hh : (W,v,Z) ∈ joint M δ x z s t ↔ (W,w,Z) ∈ joint M δ x z s t := by
      simp only [joint,mem_ofPred_eq,he]
    dsimp only
    by_cases h₁ : (W,v,Z) ∈ joint M δ x z s t
    · rw [indicator_of_mem h₁,indicator_of_mem (hh.mp h₁)]
      rfl
    rw [indicator_of_notMem h₁,indicator_of_notMem (mt hh.mpr h₁)])
  rw [integral_indicator_one hs,integral_indicator_one hs] at hi
  linarith only [(abs_le.mp hi).2,base_twin h ρ P Q₀ τ s t M δ x z]

theorem avoid (h : Brownian.Law σ 2)
    (hm : Marginal μ (base σ Q₀ τ M) univ T₀ ε)
    (hδ : ∀ i, avgChance σ Q₀ ρ M (10*δ) x θ.s (θ.z i) ≤ η) (P : FieldLaw) :
    Except (law ρ μ P Q₀) (θ.m*(chance σ P M (10*δ) x θ.t 0*η+ε)) (Avoid θ M δ x) := by
  have hv (i : Fin θ.m) : Except (law ρ μ P Q₀)
      (chance σ P M (10*δ) x θ.t 0*η+ε)
      (fun w => w ∉ joint M (10*δ) x (θ.z i) θ.s θ.t) := by
    rw [Comparison.Endpoint.Except]
    simp only [not_not,ofPred_mem_eq]
    exact (marginal_twin h hm ρ P θ.s θ.t _ _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hδ _) measureReal_nonneg) le_rfl)
  unfold Avoid
  simpa only [Finset.card_univ,Fintype.card_fin,Finset.mem_univ,forall_true_left,joint,
    mem_ofPred_eq] using all_except (S := Finset.univ)
      (P := fun i w => w ∉ joint M (10*δ) x (θ.z i) θ.s θ.t) (fun i _ => hv i)

end Average

end
end KPZ.Jump
