module

public import KPZ.Intrinsic.Tightness

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Intrinsic Intervals Comparison.Endpoint

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {P : ℕ → Timeline → Prop} {ε : ℝ}

def Samples (W A : ℕ → ℝ) (P : ℕ → Timeline → Prop) (F : Passage) :=
  ∃ (l : ℕ → ℕ) (ω : ℕ → Timeline), Tendsto l atTop atTop ∧
    (∀ j, P (l j) (ω j)) ∧ Tendsto (fun j => field (l j) (W (l j)) (A (l j)) (ω j)) atTop (𝓝 F)

def SamplesAlong (k : ℕ → ℕ) (W A : ℕ → ℝ) (P : ℕ → Timeline → Prop) (F : Passage) :=
  ∃ (l : ℕ → ℕ) (ω : ℕ → Timeline), Tendsto l atTop atTop ∧
    (∀ j, P (k (l j)) (ω j)) ∧
    Tendsto (fun j => field (k (l j)) (W (k (l j))) (A (k (l j))) (ω j)) atTop (𝓝 F)

private def tailSet (k : ℕ → ℕ) (W A : ℕ → ℝ) (P : ℕ → Timeline → Prop) (m : ℕ) : Set Passage :=
  {F | ∃ n ≥ m, ∃ ρ, P (k n) ρ ∧ field (k n) (W (k n)) (A (k n)) ρ = F}

private theorem tail_sample (h : ∀ m, F ∈ closure (tailSet k W A P m)) : SamplesAlong k W A P F := by
  obtain ⟨U,hU⟩ := exists_antitone_basis (𝓝 F)
  have hv (m : ℕ) : ∃ n ≥ m, ∃ ρ, P (k n) ρ ∧ field (k n) (W (k n)) (A (k n)) ρ ∈ U m := by
    obtain ⟨f,hu,n,hn,ρ,hp,he⟩ := mem_closure_iff_nhds.mp (h m) _ (hU.mem m)
    exact ⟨n,hn,ρ,hp,he ▸ hu⟩
  choose n hn ρ hp hu using hv
  refine ⟨n,ρ,tendsto_atTop_mono hn tendsto_id,hp,hU.toHasBasis.tendsto_right_iff.mpr ?_⟩
  intro m _
  filter_upwards [eventually_ge_atTop m] with j hj
  exact hU.antitone hj (hu j)

theorem samples_along
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν))
    (he : 0 ≤ ε) (h : ∀ᶠ n in atTop, Except process ε (P (k n))) :
    Except (ν : Measure Passage) ε (SamplesAlong k W A P) := by
  let R (m : ℕ) := (closure (tailSet k W A P m))ᶜ
  have ho (m : ℕ) : IsOpen (R m) := isClosed_closure.isOpen_compl
  have hm : Monotone R := by
    intro i j hij
    apply compl_subset_compl.mpr
    apply closure_mono
    rintro f ⟨n,hn,ρ,hp,he⟩
    exact ⟨n,hij.trans hn,ρ,hp,he⟩
  have h₀ (m : ℕ) : (ν : Measure Passage) (R m) ≤ ENNReal.ofReal ε := by
    apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hf (ho m)).trans
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop m,h] with j hj hp
    rw [law_eq,Measure.map_apply (measurable_field _ _ _) (ho m).measurableSet]
    apply le_trans _ (ENNReal.ofReal_le_ofReal hp)
    rw [ofReal_measureReal]
    apply measure_mono
    intro ρ hρ hn
    exact hρ (subset_closure (show field (k j) (W (k j)) (A (k j)) ρ ∈ tailSet k W A P m
      from ⟨j,hj,ρ,hn,rfl⟩))
  have h₁ : (ν : Measure Passage) (⋃ m, R m) ≤ ENNReal.ofReal ε :=
    le_of_tendsto (tendsto_measure_iUnion_atTop hm) (Eventually.of_forall h₀)
  have h₂ : {f | ¬SamplesAlong k W A P f} ⊆ ⋃ m, R m := by
    intro f hn
    by_contra hb
    exact hn (tail_sample (fun m => by_contra fun hh => hb (mem_iUnion.mpr ⟨m,hh⟩)))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono h₂).trans h₁)).trans_eq (ENNReal.toReal_ofReal he)

theorem samples (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν))
    (he : 0 ≤ ε) (h : ∀ᶠ n in atTop, Except process ε (P n)) :
    Except (ν : Measure Passage) ε (Samples W A P) := by
  apply (samples_along hf he (hk.eventually h)).imp
  rintro F ⟨l,ω,hl,hp,ht⟩
  exact ⟨k ∘ l,ω,hk.comp hl,hp,ht⟩

theorem samples_ae (hk : Tendsto k atTop atTop)
    (hf : Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν))
    (P : ℝ → ℕ → Timeline → Prop) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r : ℝ, 1 ≤ r → ∀ᶠ n in atTop, Except process (C*Real.exp (-r)) (P r n)) :
    ∀ᵐ F ∂(ν : Measure Passage), ∃ r : ℝ, 1 ≤ r ∧ Samples W A (P r) F := by
  rw [ae_iff,← measureReal_eq_zero_iff (measure_ne_top _ _)]
  apply le_antisymm _ measureReal_nonneg
  have ht := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
  rw [mul_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  exact (samples hk hf (mul_nonneg hC (Real.exp_pos _).le) (h r hr)).imp
    (fun _ hs => ⟨r,hr,hs⟩)

end
end KPZ.Geodesics
