module

public import KPZ.Range.OneSided

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals
open Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {s : ℝ≥0} {C p r D A U H G R q v d t : ℝ} {i j o : ℤ} {S : Set ℝ}
  {ω : Slice} {ρ : Timeline} {B : Box} {m k : ℕ} {w : List Move}
variable {L ε δ : ℝ} {ν : Slice} {h : ℝ≥0} {x y x' y' : ℤ}

theorem merge {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → Fin N) {α : ℝ} (hα : 0 < α) (hN : N*α < 1) :
    ∃ g : Fin N → Fin N, μ.real {ω | g (f ω) ≠ f ω} ≤ N*α ∧
      ∀ j, μ {ω | g (f ω) = j} = 0 ∨ ENNReal.ofReal α ≤ μ {ω | g (f ω) = j} := by
  let common := fun i => α ≤ μ.real {ω | f ω = i}
  let E := fun i => {ω | f ω = i ∧ ¬ common i}
  have hb : μ.real {ω | ¬ common (f ω)} ≤ N*α := by
    have he (i : Fin N) : μ.real (E i) ≤ α := by
      by_cases h : common i
      · simpa [E,h] using hα.le
      simpa [E,h] using (lt_of_not_ge h).le
    apply le_trans _ ((measureReal_iUnion_fintype_le E).trans
      ((Finset.sum_le_sum (fun i _ => he i)).trans ?_))
    · exact measureReal_mono fun ω h => Set.mem_iUnion.mpr ⟨f ω,rfl,h⟩
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  obtain ⟨j,hj⟩ : ∃ i, common i := by
    by_contra! h
    have h₀ : (1:ℝ) ≤ N*α := by simpa [h] using hb
    exact hN.not_ge h₀
  classical
  let g : Fin N → Fin N := fun i => if common i then i else j
  have hg (i) : common (g i) := by unfold g; split <;> assumption
  refine ⟨g,le_trans (measureReal_mono ?_) hb,?_⟩
  · exact fun ω h h₀ => h (ite_eq_left h₀)
  intro i
  by_cases h : common i
  · right
    have h₀ := ENNReal.ofReal_le_ofReal h
    rw [ofReal_measureReal] at h₀
    refine h₀.trans (measure_mono ?_)
    intro ω he
    change f ω = i at he
    change g (f ω) = i
    rw [he,show g i = i from ite_eq_left h]
  · left
    have h₀ : {ω | g (f ω) = i} = ∅ := Set.eq_empty_of_forall_notMem fun ω he =>
      h ((show g (f ω) = i from he) ▸ hg _)
    rw [h₀,measure_empty]

theorem choose_atom (hδ : 0 < δ) {N : ℕ} (hN : 0 < N) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ N*α < 1 ∧ N*α ≤ δ/2 := by
  let α := min (1/2) (δ/2) / N
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
  have hα : 0 < α := by unfold α; positivity
  have he : N*α = min (1/2) (δ/2) := mul_div_cancel₀ _ (by positivity)
  have hl : N*α < 1 := he.trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  exact ⟨α,hα,(le_mul_of_one_le_left hα.le hN').trans hl.le,hl,he.trans_le (min_le_right _ _)⟩

theorem letters (hL : 1 ≤ L) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      ∀ᶠ s : ℝ≥0 in atTop, ∀ (c : ℤ) (B : Box), (∀ x ∈ B, |(x:ℝ)-c| ≤ L*spatialWidth s) →
      ∃ (code : History → Fin N) (G : Set Slice), Measurable code ∧ MeasurableSet G ∧
        (clocks s).real Gᶜ ≤ δ ∧
        (∀ j, (clocks s) {ω | code (ω B) = j} = 0 ∨
          ENNReal.ofReal α ≤ (clocks s) {ω | code (ω B) = j}) ∧
        ∀ ω ∈ G, ∀ ν ∈ G, code (ω B) = code (ν B) → ∀ x ∈ B, ∀ y ∈ B,
          Attained s B x y ω → passageScore x y ν ≠ ⊥ ∧ Q0 s x y ν-Q0 s x y ω ≤ ε*beta s := by
  obtain ⟨N,hN,h⟩ := quantize_block hL hε (half_pos hδ)
  obtain ⟨α,hα,hα',hl,hd⟩ := choose_atom hδ hN
  refine ⟨N,hN,α,hα,hα',?_⟩
  filter_upwards [h] with s h c B hB
  obtain ⟨f,G,hf,hG,hp,hc⟩ := h c B hB
  obtain ⟨g,hg,ha⟩ := merge (clocks s) (fun ω => f (ω B)) hα hl
  let H := {ω : Slice | g (f (ω B)) = f (ω B)}
  have h₀ : Measurable (g ∘ f) := Measurable.of_discrete
  have h₁ : MeasurableSet H :=
    measurableSet_eq_fun (h₀.comp (measurable_pi_apply B)) (hf.comp (measurable_pi_apply B))
  refine ⟨g ∘ f,G ∩ H,h₀,hG.inter h₁,?_,ha,?_⟩
  · rw [Set.compl_inter]
    exact (measureReal_union_le _ _).trans
      ((add_le_add hp (hg.trans hd)).trans_eq (add_halves _))
  rintro ω ⟨hω,h₁⟩ ν ⟨hν,h₂⟩ he
  exact hc ω hω ν hν (h₁.symm.trans (he.trans h₂))

end
end KPZ.Range
