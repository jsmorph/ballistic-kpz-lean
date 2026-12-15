module

public import KPZ.Spatial.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

@[expose] public section

namespace KPZ.Spatial

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Set KPZDirectedLandscape.FieldProbability
variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem tight {Q : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (ht : Tendsto Q atTop (𝓝 μ)) : IsTightMeasureSet (range fun j => (Q j : Measure X)) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have h₀ := ht.isCompact_insert_range.closure_of_subset (subset_insert μ (range Q))
  apply (isTightMeasureSet_of_isCompact_closure h₀).subset
  rintro _ ⟨j,rfl⟩
  exact ⟨Q j,mem_range_self j,rfl⟩

theorem joint_subsequence {Q : ℕ → ProbabilityMeasure X} {S : ℕ → ProbabilityMeasure Y}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {P : ℕ → ProbabilityMeasure (X × Y)}
    (hq : Tendsto Q atTop (𝓝 μ)) (hs : Tendsto S atTop (𝓝 ν))
    (hf : ∀ n, MeasurePreserving Prod.fst (P n : Measure (X × Y)) (Q n))
    (hg : ∀ n, MeasurePreserving Prod.snd (P n : Measure (X × Y)) (S n)) :
    ∃ (Z : ProbabilityMeasure (X × Y)) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (P ∘ k) atTop (𝓝 Z) ∧ MeasurePreserving Prod.fst (Z : Measure (X × Y)) μ ∧
      MeasurePreserving Prod.snd (Z : Measure (X × Y)) ν := by
  have ht : IsTightMeasureSet (range fun n => (P n : Measure (X × Y))) := by
    apply IsTightMeasureSet.prodMk
    · apply (tight hq).subset
      rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n,(hf n).map_eq.symm⟩
    · apply (tight hs).subset
      rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n,(hg n).map_eq.symm⟩
  obtain ⟨Z,k,hk,hZ⟩ := exists_subseq_tendsto_of_tight P ht
  refine ⟨Z,k,hk,hZ,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩⟩
  · have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hZ continuous_fst
    have he : Z.map Prod.fst = μ := tendsto_nhds_unique hm
      ((hq.comp hk.tendsto_atTop).congr fun j => ProbabilityMeasure.toMeasure_injective
        (hf (k j)).map_eq.symm)
    exact congrArg ProbabilityMeasure.toMeasure he
  · have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hZ continuous_snd
    have he : Z.map Prod.snd = ν := tendsto_nhds_unique hm
      ((hs.comp hk.tendsto_atTop).congr fun j => ProbabilityMeasure.toMeasure_injective
        (hg (k j)).map_eq.symm)
    exact congrArg ProbabilityMeasure.toMeasure he

open Comparison.Endpoint

theorem closed_limit {Q : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {t : ℕ → Y} {τ : Y} {P : Y → X → Prop} {δ : ℝ}
    (hq : Tendsto Q atTop (𝓝 μ)) (ht : Tendsto t atTop (𝓝 τ))
    (hc : IsClosed {p : Y × X | P p.1 p.2})
    (h : ∀ᶠ j : ℕ in atTop, Except (Q j : Measure X) δ (P (t j))) :
    Except (μ : Measure X) δ (P τ) := by
  have hd : 0 ≤ δ := by
    obtain ⟨_,he⟩ := h.exists
    exact measureReal_nonneg.trans he
  let G := {p : Y × X | P p.1 p.2}ᶜ
  have he (S : ProbabilityMeasure X) (s : Y) :
      ((diracProba s).prod S : Measure (Y × X)) G = (S : Measure X) {x | ¬P s x} := by
    rw [ProbabilityMeasure.toMeasure_prod]
    change ((Measure.dirac s).prod (S : Measure X)) G = _
    rw [Measure.dirac_prod,Measure.map_apply (by fun_prop) hc.isOpen_compl.measurableSet]
    rfl
  have hp : Tendsto (fun j => (diracProba (t j)).prod (Q j)) atTop
      (𝓝 ((diracProba τ).prod μ)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (((continuous_diracProba.tendsto _).comp ht).prodMk_nhds hq)
  have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp
    (show IsOpen G from hc.isOpen_compl)
  simp only [he] at hu
  rw [Comparison.Endpoint.Except,measureReal_def,← ENNReal.le_ofReal_iff_toReal_le
    (measure_ne_top _ _) hd]
  apply hu.trans
  refine liminf_le_of_le (h := ?_)
  intro b hb
  obtain ⟨j,hj,hb⟩ := (h.and hb).exists
  exact hb.trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd).mpr hj)

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open Drift Intrinsic
variable {σ : LineLaw} {ν : FieldLaw} {τ : Time} {ι : Type} [Fintype ι]
variable {a b : ι → ℝ} {L δ : ℝ}

omit [Fintype ι] in
theorem agree_closed (a b : ι → ℝ) (L : ℝ) :
    IsClosed {z : Time × Family ι | Agree a b L z.1 z.2} := by
  simp only [Agree,Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_iInter fun x => isClosed_iInter fun _ => ?_
  apply isClosed_eq
  · exact continuous_snd.fst.eval (by fun_prop)
  · exact ((continuous_apply i).comp continuous_snd.snd).eval (by fun_prop)

theorem kernel_limit {Q : ℕ → FieldLaw} {t : ℕ → Time}
    (hq : Tendsto Q atTop (𝓝 ν)) (ht : Tendsto t atTop (𝓝 τ))
    (h : ∀ᶠ j in atTop, ∃ P : ProbabilityMeasure (Family ι),
      MeasurePreserving Prod.fst (P : Measure (Family ι)) (Q j) ∧
      MeasurePreserving Prod.snd (P : Measure (Family ι)) (Measure.pi fun _ => (Q j : Measure Passage)) ∧
      Except (P : Measure (Family ι)) δ (Agree a b L (t j))) :
    ∃ P : ProbabilityMeasure (Family ι),
      MeasurePreserving Prod.fst (P : Measure (Family ι)) ν ∧
      MeasurePreserving Prod.snd (P : Measure (Family ι)) (Measure.pi fun _ => (ν : Measure Passage)) ∧
      Except (P : Measure (Family ι)) δ (Agree a b L τ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  choose P hf hg hp using fun j : ℕ => hN (j+N) (Nat.le_add_left _ _)
  have hx := hq.comp (tendsto_add_atTop_nat N)
  have hy : Tendsto (fun j => ProbabilityMeasure.pi (fun _ : ι => Q (j+N))) atTop
      (𝓝 (ProbabilityMeasure.pi fun _ : ι => ν)) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun _ => hx)
  obtain ⟨Z,k,hk,hZ,h₁,h₂⟩ := joint_subsequence (P := P) hx hy hf hg
  refine ⟨Z,h₁,h₂,?_⟩
  let : PolishSpace Time := isOpen_Ioi.polishSpace
  exact closed_limit hZ ((ht.comp (tendsto_add_atTop_nat N)).comp hk.tendsto_atTop)
    (agree_closed a b L) (Eventually.of_forall fun j => hp (k j))

end
end KPZ.Spatial
