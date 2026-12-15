module

public import KPZ.Response.Probe

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Harris ProbabilityTheory

namespace Ramp

open Exposure

variable {ι : Type*} {n : ℕ} {S : Finset ι} {P : ι → Probe n}
    {B : Box} {D : ℝ}

def Overlap (S : Finset ι) (P : ι → Probe n) (D : ℝ) : Prop :=
  ∀ i ∈ S, ∃ T : Finset ι, T ⊆ S ∧ (T.card:ℝ) ≤ D ∧
    ∀ j ∈ S, j ∉ T → (P i).Apart (P j)

def total (B : Box) (t : ℝ≥0) (S : Finset ι) (P : ι → Probe n) (r : Sequence n) :=
  ∑ i ∈ S, Probe.signal B t (P i) r

private theorem row (h : Overlap S P D) (hs : ∀ i ∈ S, (P i).region ⊆ B)
    (t : ℝ≥0) {i : ι} (hi : i ∈ S) :
    (∑ j ∈ S, ∫ r, Probe.signal B t (P i) r * Probe.signal B t (P j) r ∂law B t n) ≤ D := by
  classical
  obtain ⟨T,hT,hc,ha⟩ := h i hi
  let f (j : ι) := if j ∈ T then (1:ℝ) else 0
  have hf : (∑ j ∈ S, f j) = (T.card:ℝ) := by
    rw [← Finset.sum_subset hT (fun j _ hj => show f j = 0 from ite_eq_right hj)]
    simp [f,Finset.sum_ite_mem]
  refine le_trans (Finset.sum_le_sum ?_) (hf.le.trans hc)
  intro j hj
  by_cases h : j ∈ T
  · rw [show f j = 1 from ite_eq_left h]
    exact Probe.product_le _ _ _ _
  · rw [show f j = 0 from ite_eq_right h]
    exact Probe.apart_le (hs i hi) (hs j hj) t (ha j hj h)

theorem Overlap.second (h : Overlap S P D) (hs : ∀ i ∈ S, (P i).region ⊆ B)
    (t : ℝ≥0) :
    (∫ r, (total B t S P r)^2 ∂law B t n) ≤ S.card * D := by
  simp only [total,sq,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _
    (fun _ _ => Probe.product_int _ _ _ _))]
  simp_rw [integral_finsetSum _ (fun _ _ => Probe.product_int B t _ _)]
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s := S) (fun i hi => row h hs t hi)

theorem total_bound (B : Box) (t : ℝ≥0) (S : Finset ι) (P : ι → Probe n) (r : Sequence n) :
    |total B t S P r| ≤ S.card := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa [Probe.signal] using Finset.sum_le_sum (s := S) (fun i _ =>
    centered_bound B t (P i).panel (P i).event r)

theorem Overlap.first (h : Overlap S P D) (hs : ∀ i ∈ S, (P i).region ⊆ B)
    (t : ℝ≥0) :
    (∫ r, |total B t S P r| ∂law B t n) ≤ √(S.card * D) := by
  let X (r : Sequence n) := |total B t S P r|
  have hx : MemLp X 2 (law B t n) := by
    apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable (S.card:ℝ)
    filter_upwards with r
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact total_bound _ _ _ _ _
  have he := variance_nonneg X (law B t n)
  rw [variance_eq_sub hx] at he
  simp only [Pi.pow_apply,X,sq_abs] at he
  exact le_sqrt_of_sq_le ((sub_nonneg.mp he).trans (h.second hs t))

end Ramp

end Response

end
end KPZ
