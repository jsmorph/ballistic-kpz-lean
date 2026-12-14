module

public import KPZ.StripBounds

@[expose] public section

namespace KPZ

open MeasureTheory Filter
open scoped NNReal
noncomputable section

variable {H m n : ℕ} {τ : ℝ≥0} {p : ℝ}

@[fun_prop] theorem measurable_collapse : Measurable (collapse (n := n)) :=
  (collapse_grid 1 n).measurable

def gridMax (p : ℝ) (ω : Fin n → Slice) : ℝ := tilted p 0 (collapse ω)

@[fun_prop] theorem measurable_gridMax (p : ℝ) : Measurable (gridMax (n := n) p) := by
  unfold gridMax
  fun_prop

theorem gridMax_integrable (p : ℝ) (τ : ℝ≥0) (n : ℕ) :
    Integrable (gridMax p) (grid τ n) :=
  (collapse_grid τ n).integrable_comp_of_integrable (tilted_integrable _ _ _)

theorem gridMax_mean (p : ℝ) (τ : ℝ≥0) (n : ℕ) :
    ∫ ω, gridMax p ω ∂grid τ n = tiltMean p (n*τ) :=
  integral_preserving (collapse_grid τ n) (measurable_tilted p 0)

theorem ae_gridMax_nonneg (p : ℝ) (τ : ℝ≥0) (n : ℕ) :
    ∀ᵐ ω ∂grid τ n, 0 ≤ gridMax p ω := by
  filter_upwards [(collapse_grid τ n).quasiMeasurePreserving.ae (finite_depth _)] with ω h
  exact (h 0).tilted_nonneg p

theorem grid_continue (p : ℝ) (τ : ℝ≥0) (m n : ℕ) :
    ∀ᵐ ω ∂grid τ m, gridMax p ω + tiltMean p (n*τ) ≤
      ∫ ν, gridMax p (Fin.append ω ν) ∂grid τ n := by
  have hi := (append_grid τ m n).integrable_comp_of_integrable (gridMax_integrable p _ _)
  have hd (n : ℕ) := (collapse_grid τ n).quasiMeasurePreserving.ae (finite_depth _)
  have hj := (append_grid τ m n).quasiMeasurePreserving.ae (hd (m+n))
  filter_upwards [grid_consistent τ m,hd m,Measure.ae_ae_of_ae_prod hj,hi.prod_right_ae]
    with ω hc hw hjoin hi'
  have hω := collapse_consistent hc
  obtain ⟨B,w,h,e⟩ := (hw 0).tilted_attained hω p
  have hM := (collapse_grid τ n).integrable_comp_of_integrable
    (tilted_integrable p (endpoint 0 w) _)
  simp only [Function.comp_def] at hM hi'
  calc
    _ = ∫ ν, tiltScore p w + tilted p (endpoint 0 w) (collapse ν) ∂grid τ n := by
      rw [integral_add (integrable_const _) hM,integral_const,probReal_univ,one_smul,
        integral_preserving (collapse_grid τ n) (measurable_tilted p _),tiltMean_eq]
      exact congrArg (· + tiltMean p (n*τ)) e
    _ ≤ _ := by
      apply integral_mono_ae ((integrable_const _).add hM) hi'
      filter_upwards [grid_consistent τ n,hd n,hjoin] with ν hν he ha
      simpa only [Function.comp_apply,Pi.add_apply,gridMax,collapse_append] using
        continue_tilted p h hω (collapse_consistent hν) (he _) (by
          rw [← collapse_append]; exact ha 0)

def Known (m : ℕ) (A : Set (Fin H → Slice)) : Prop :=
  MeasurableSet A ∧ ∀ ω ν : Fin H → Slice, (∀ i : Fin H, i.val < m → ω i = ν i) →
    (ω ∈ A ↔ ν ∈ A)

theorem Known.mono {A : Set (Fin H → Slice)} (h : Known m A) (hm : m ≤ n) : Known n A :=
  ⟨h.1,fun ω ν g => h.2 ω ν fun i hi => g i (hi.trans_le hm)⟩

theorem Known.diff {A B : Set (Fin H → Slice)} (h : Known m A) (g : Known m B) :
    Known m (A \ B) := by
  refine ⟨h.1.diff g.1,fun ω ν e => ?_⟩
  simp only [Set.mem_sdiff,h.2 ω ν e,g.2 ω ν e]

theorem Known.append_iff {A : Set (Fin (m+n) → Slice)} (hA : Known m A)
    (ω : Fin m → Slice) (ν ν' : Fin n → Slice) :
    Fin.append ω ν ∈ A ↔ Fin.append ω ν' ∈ A := by
  apply hA.2
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j : Fin m, i = j.castAdd n := ⟨⟨i.val,hi⟩,rfl⟩
  rw [Fin.append_left,Fin.append_left]

theorem grid_prefix_integral (p : ℝ) (τ : ℝ≥0) {A : Set (Fin (m+n) → Slice)}
    (hA : Known m A) :
    ∫ ω in A, gridMax p (part 0 m ω) + tiltMean p (n*τ) ∂grid τ (m+n) ≤
      ∫ ω in A, gridMax p ω ∂grid τ (m+n) := by
  let F := fun ω : Fin (m+n) → Slice => gridMax p (part 0 m ω) + tiltMean p (n*τ)
  have hF : Integrable F (grid τ (m+n)) :=
    ((part_grid τ (show 0+m ≤ m+n by omega)).integrable_comp_of_integrable
      (gridMax_integrable p τ m)).add (integrable_const _)
  let P := append_grid τ m n
  have hi := P.integrable_comp_of_integrable (hF.indicator hA.1)
  have hj := P.integrable_comp_of_integrable ((gridMax_integrable p τ (m+n)).indicator hA.1)
  simp only [Function.comp_def] at hi hj
  rw [← integral_indicator hA.1,← integral_indicator hA.1,
    ← integral_preserving P (f := A.indicator F) ((show Measurable F by unfold F; fun_prop).indicator hA.1),
    ← integral_preserving P (f := A.indicator (gridMax p)) ((measurable_gridMax p).indicator hA.1),
    integral_prod _ hi,integral_prod _ hj]
  apply integral_mono_ae hi.integral_prod_left hj.integral_prod_left
  filter_upwards [grid_continue p τ m n] with ω h
  by_cases hω : Fin.append ω (fun _ : Fin n => fun _ => []) ∈ A
  · have ha (ν : Fin n → Slice) := (hA.append_iff ω ν _).mpr hω
    simpa only [Function.comp_apply,Set.indicator_of_mem (ha _),F,part_start,integral_const,
      probReal_univ,one_smul] using h
  · have ha (ν : Fin n → Slice) := mt (hA.append_iff ω ν _).mp hω
    simp only [Set.indicator_of_notMem (ha _),le_refl]

end
end KPZ
