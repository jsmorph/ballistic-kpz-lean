module

public import KPZ.MarkedRows.Selection
public import KPZ.Gain.Increases

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered Gain Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {s : ℝ≥0} {a b u v p A C D E K L U δ ε : ℝ}

structure Coupling (μ : Measure Ω) (s : ℝ≥0) (n : ℕ) where
  old : Ω → Sample n
  new : Ω → Sample n
  replace : Fin n → Ω → Sample n
  old_law : MeasurePreserving old μ (grid s n)
  new_law : MeasurePreserving new μ (grid s n)
  replace_law : ∀ i, MeasurePreserving (replace i) μ (grid s n)
  same : ∀ i ω, replace i ω i = new ω i
  other : ∀ i j, j ≠ i → ∀ ω, replace i ω j = old ω j

namespace Coupling

variable (W : Coupling μ s n)

def increase (i : Fin n) (ω : Ω) :=
  max (value s (W.replace i ω) - value s (W.old ω)) 0

theorem increase_nonneg (i : Fin n) (ω : Ω) : 0 ≤ W.increase i ω := le_max_right _ _

theorem value_measurable (s : ℝ≥0) (n : ℕ) : Measurable (value s (n := n)) :=
  ((measurable_Q0 _ _ _).comp (first_measure s (le_refl n)).measurable).div_const _

theorem increase_measurable (i : Fin n) : Measurable (W.increase i) :=
  (((value_measurable _ _).comp (W.replace_law i).measurable).sub
    ((value_measurable _ _).comp W.old_law.measurable)).max measurable_const

theorem regular :
    ∀ᵐ ω ∂μ, RegularSample (W.old ω) ∧ ∀ i, RegularSample (W.replace i ω) :=
  (W.old_law.quasiMeasurePreserving.ae (regular_sample _ _)).and <| ae_all_iff.mpr fun i =>
    (W.replace_law i).quasiMeasurePreserving.ae (regular_sample _ _)

structure Route (D : ℝ) where
  x : Ω → ℕ → ℤ
  R : Fin n → Ω → ℝ
  one : ∀ i ω, 1 ≤ R i ω
  cost : Integrable (fun ω => ∑ i, R i ω) μ
  mean : (∫ ω, ∑ i, R i ω ∂μ) ≤ D*n
  measurable : Measurable (fun ω => ∑ i, R i ω)
  path : ∀ᵐ ω ∂μ, Chosen s (W.old ω) (x ω) (fun i => R i ω)

theorem routes :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ n : ℕ, 1 ≤ n →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (W : Coupling μ s n), Nonempty (W.Route D) := by
  obtain ⟨D,hD,h⟩ := selected
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with s hs n hn Ω _ μ W
  obtain ⟨x,R,_,hm,hr,hi,he,hx⟩ := hs n hn
  have hf : Measurable (fun ω => ∑ i, R i ω) := Finset.measurable_fun_sum _ fun _ _ => hm _
  refine ⟨⟨x ∘ W.old,fun i => R i ∘ W.old,fun _ _ => hr _ _,
    W.old_law.integrable_comp_of_integrable (integrable_finsetSum _ fun i _ => hi i),?_,
    hf.comp W.old_law.measurable,W.old_law.quasiMeasurePreserving.ae hx⟩⟩
  simp only [Function.comp_apply]
  rw [integral_preserving W.old_law hf,integral_finsetSum _ fun i _ => hi i]
  exact he

end Coupling

theorem variation_prefix {z : ℕ → ℤ} (h : z 0 = 0) (i : Fin n) :
    |(z i.val:ℝ)| ≤ variation n z := by
  let f (j : ℕ) := (z j:ℝ)
  have he : (∑ j ∈ Finset.range i.val, (f (j+1)-f j)) = f i.val := by
    rw [Finset.sum_range_sub]
    simp [f,h]
  have hh : |f i.val| ≤ ∑ j ∈ Finset.range i.val, |f (j+1)-f j| :=
    he ▸ Finset.abs_sum_le_sum_abs _ _
  unfold variation
  rw [Fin.sum_univ_eq_sum_range (fun j => |f (j+1)-f j|)]
  exact hh.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono i.isLt.le)
    (fun _ _ _ => abs_nonneg _))

end
end KPZ.MarkedRows
