module

public import KPZ.MarkedRows.Coupling

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered Gain Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {s : ℝ≥0} {a b u v p A C D E K L U δ ε : ℝ}

def shifted (s : ℝ≥0) (z : ℤ) := relabel (Equiv.addRight (size s*z))

theorem shifted_law (s : ℝ≥0) (z : ℤ) :
    MeasurePreserving (shifted s z) (clocks s) (clocks s) := relabel_clocks _ _

def cells (U : ℝ) := Finset.Icc (-⌈3*U⌉) ⌈3*U⌉

theorem cells_mem {z : ℤ} (h : |(z:ℝ)| ≤ 3*U) : z ∈ cells U := by
  have hz := h.trans (Int.le_ceil _)
  rw [← Int.cast_abs,Int.cast_le] at hz
  exact Finset.mem_Icc.mpr (abs_le.mp hz)

def missed (s : ℝ≥0) (U : ℝ) (G : Set Slice) (F : Ω → Sample n) :=
  ⋃ i : Fin n, ⋃ z ∈ cells U, (shifted s z ∘ (fun ω => F ω i)) ⁻¹' Gᶜ

variable {G : Set Slice} {F : Ω → Sample n}

theorem missed_measurable (hF : MeasurePreserving F μ (grid s n)) (hG : MeasurableSet G) (U : ℝ) :
    MeasurableSet (missed s U G F) :=
  MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ =>
    ((shifted_law s z).comp ((grid_eval s i).comp hF)).measurable hG.compl

theorem missed_bound (hF : MeasurePreserving F μ (grid s n)) (hG : MeasurableSet G)
    (hg : (clocks s).real Gᶜ ≤ δ) (U : ℝ) :
    μ.real (missed s U G F) ≤ n*((cells U).card*δ) := by
  apply (measureReal_iUnion_fintype_le _).trans
  refine (Finset.sum_le_sum (g := fun _ => (cells U).card*δ) ?_).trans_eq (by simp)
  intro i _
  apply (measureReal_biUnion_finset_le _ _).trans
  refine (Finset.sum_le_sum (g := fun _ => δ) ?_).trans_eq (by simp)
  intro z _
  exact (((shifted_law s z).comp ((grid_eval s i).comp hF)).measureReal_preimage
    hG.compl.nullMeasurableSet).trans_le hg

omit [MeasurableSpace Ω] in
theorem missed_avoid {ω : Ω} (h : ω ∉ missed s U G F) (i : Fin n) (z : ℤ)
    (hz : |(z:ℝ)| ≤ 3*U) : shifted s z (F ω i) ∈ G := by
  by_contra hn
  exact h (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion₂.mpr ⟨z,cells_mem hz,hn⟩⟩)

namespace Coupling

variable {W : Coupling μ s n}

def Covered (T : W.Route D) (U : ℝ) (G : Set Slice) (ω : Ω) :=
  (∑ i, T.R i ω) ≤ U ∧ ∀ i : Fin n, ∀ z : ℤ, |(z:ℝ)| ≤ 3*U →
    shifted s z (W.old ω i) ∈ G ∧ shifted s z (W.new ω i) ∈ G

theorem cover {η : ℝ} (hη : 0 < η) (D : ℝ) (n : ℕ) :
    ∃ U δ : ℝ, 1 ≤ U ∧ 0 < δ ∧ ∀ s : ℝ≥0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {W : Coupling μ s n} (T : W.Route D) {G : Set Slice},
      MeasurableSet G → (clocks s).real Gᶜ ≤ δ →
      ∃ B : Set Ω, MeasurableSet B ∧ μ.real B ≤ η ∧ ∀ ω ∉ B, Covered T U G ω := by
  let U := max 1 (D*n/(η/2))
  have hU : 1 ≤ U := le_max_left _ _
  have hU' : D*n ≤ U*(η/2) := (div_le_iff₀ (half_pos hη)).mp (le_max_right _ _)
  let δ := (η/4)/(n*((cells U).card:ℝ)+1)
  have hδ : 0 < δ := by unfold δ;positivity
  have hδ' : n*((cells U).card*δ) ≤ η/4 := by
    have he : δ*(n*((cells U).card:ℝ)+1) = η/4 := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hδ]
  refine ⟨U,δ,hU,hδ,?_⟩
  intro s Ω _ μ _ W T G hG hg
  let E := {ω | U ≤ ∑ i, T.R i ω}
  have he : μ.real E ≤ η/2 := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hU)
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => Finset.sum_nonneg (fun i _ => zero_le_one.trans (T.one i ω)))
      T.cost U).trans (T.mean.trans hU')
  refine ⟨E ∪ missed s U G W.old ∪ missed s U G W.new,
    ((measurableSet_le measurable_const T.measurable).union
      (missed_measurable W.old_law hG _)).union (missed_measurable W.new_law hG _),?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    have h₁ := (missed_bound W.old_law hG hg U).trans hδ'
    have h₂ := (missed_bound W.new_law hG hg U).trans hδ'
    exact (add_le_add ((measureReal_union_le _ _).trans (add_le_add he h₁)) h₂).trans_eq (by ring)
  intro ω h
  have h₀ : ω ∉ E := fun hm => h (Or.inl (Or.inl hm))
  exact ⟨(lt_of_not_ge h₀).le,fun i z hz =>
    ⟨missed_avoid (fun hm => h (Or.inl (Or.inr hm))) i z hz,
      missed_avoid (fun hm => h (Or.inr hm)) i z hz⟩⟩

end Coupling

end
end KPZ.MarkedRows
