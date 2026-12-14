module

public import KPZ.GridIndep

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open scoped Witness

abbrev Sample (n : ℕ) := Fin n → Slice
abbrev Region (n : ℕ) := Fin n → Box

variable {n : ℕ} {E E' F : Set (Sample n)}

def Coherent (ω : Sample n) := ∀ i, Consistent (ω i)

theorem coherent_ae (τ : ℝ≥0) (n : ℕ) : ∀ᵐ ω ∂grid τ n, Coherent ω :=
  grid_consistent τ n

theorem agree {A : Region n} {ω ν : Sample n} (hω : Coherent ω) (hν : Coherent ν)
    (he : observe A ω = observe A ν) (i : Fin n) {B : Box} (hB : B ⊆ A i) :
    ω i B = ν i B := by
  rw [← hω i _ _ hB,← hν i _ _ hB]
  exact congrArg (restrict B) (congrFun he i)

/-- On E, the observations in R determine both E and the entire region R.
On E', the observations outside R force F for every coherent completion. -/
theorem exposure (τ : ℝ≥0) (D : Region n) (R : Sample n → Region n)
    (hsub : E' ⊆ E)
    (hread : ∀ ω ν, Coherent ω → Coherent ν → ω ∈ E →
      observe (R ω) ω = observe (R ω) ν → ν ∈ E ∧ R ν = R ω)
    (hforce : ∀ ω ν, Coherent ω → Coherent ν → ω ∈ E' →
      observe (D \ R ω) ω = observe (D \ R ω) ν → ν ∈ F) :
    (grid τ n).real E' ≤ (grid τ n).real E * (grid τ n).real F := by
  let V (A : Region n) := {u | ∃ ω ∈ E, Coherent ω ∧ R ω = A ∧ observe A ω = u}
  let W (A : Region n) := {u | ∃ ω ∈ E', Coherent ω ∧ R ω = A ∧ observe (D \ A) ω = u}
  let X (A : Region n) := observe A ⁻¹' V A
  let Y (A : Region n) := observe (D \ A) ⁻¹' W A
  let μ := grid τ n
  have hx (A : Region n) {ν} (hν : Coherent ν) (h : ν ∈ X A) : ν ∈ E ∧ R ν = A := by
    obtain ⟨ω,hω,hc,rfl,he⟩ := h
    exact hread ω ν hc hν hω he
  have hy (A : Region n) : μ (Y A) ≤ μ F := by
    apply measure_mono_ae
    filter_upwards [coherent_ae τ n] with ν hν h
    obtain ⟨ω,hω,hc,rfl,he⟩ := h
    exact hforce ω ν hc hν hω he
  have hd : Pairwise (Function.onFun (AEDisjoint μ) X) := by
    intro A B h
    change μ (X A ∩ X B) = 0
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [coherent_ae τ n] with ν hν
    exact fun he => h ((hx _ hν he.1).2.symm.trans (hx _ hν he.2).2)
  have hsum : ∑' A, μ (X A) ≤ μ E := by
    rw [← measure_iUnion₀ hd (fun A => ((measurable_observe A) (.of_discrete)).nullMeasurableSet)]
    apply measure_mono_ae
    filter_upwards [coherent_ae τ n] with ν hν h
    obtain ⟨A,hA⟩ := Set.mem_iUnion.mp h
    exact (hx _ hν hA).1
  have hcover : μ E' ≤ μ (⋃ A, X A ∩ Y A) := by
    apply measure_mono_ae
    filter_upwards [coherent_ae τ n] with ω hc h
    exact Set.mem_iUnion.mpr ⟨R ω,⟨ω,hsub h,hc,rfl,rfl⟩,⟨ω,h,hc,rfl,rfl⟩⟩
  rw [Measure.real,Measure.real,Measure.real,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (by finiteness)
  apply hcover.trans ((measure_iUnion_le _).trans _)
  apply le_trans _ (mul_le_mul_left hsum (μ F))
  rw [← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro A
  have hi := grid_indep (A := A) (B := D \ A) (fun _ => Finset.disjoint_sdiff) τ
  have he : μ (X A ∩ Y A) = μ (X A) * μ (Y A) :=
    hi.measure_inter_preimage_eq_mul _ _ .of_discrete .of_discrete
  exact he.le.trans (mul_le_mul_right (hy A) _)

end
end KPZ.Barrier
