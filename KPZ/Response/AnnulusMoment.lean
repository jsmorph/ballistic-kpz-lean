module

public import KPZ.Response.AnnulusPacking

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Coarse
open scoped Classical ENNReal

variable {ι : Type} [Fintype ι] {s : Finset Tile} {U : Set Input} {Q : ℝ} {r : ℝ≥0}
    {M : ℝ≥0∞} {E : Tile → Set Input} {F : ι → Tile → Set Input}

private theorem square_bound (h : ∀ z ∈ s, E z ⊆ ⋃ k, F k z) (y : Input) :
    count s E y ^ 2 ≤ Fintype.card ι * ∑ k, count s (F k) y ^ 2 := by
  let A (k : ι) := points s (F k) y
  have hh : points s E y ⊆ Finset.univ.biUnion A := by
    intro z hz
    obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (h z hz he)
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hz,hk⟩⟩
  have h₁ := (Finset.card_le_card hh).trans Finset.card_biUnion_le
  have h₂ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℕ))
    (fun k => (A k).card)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at h₂
  have h₃ := (Nat.pow_le_pow_left h₁ 2).trans h₂
  unfold count
  exact_mod_cast h₃

theorem moment_union (h : ∀ z ∈ s, E z ⊆ ⋃ k, F k z)
    (hf : ∀ k, ∀ z ∈ s, MeasurableSet (F k z)) (hb : ∀ k, Coarse.moment s U (F k) 2 ≤ M) :
    Coarse.moment s U E 2 ≤ (Fintype.card ι:ℝ≥0∞)^2 * M := by
  unfold Coarse.moment
  apply (lintegral_mono (square_bound h)).trans
  rw [lintegral_const_mul' _ _ (by finiteness),lintegral_finsetSum _ (fun i _ =>
    (measurable_count (hf i)).pow_const 2)]
  rw [sq,mul_assoc]
  apply mul_le_mul_right
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans_eq ?_
  simp

theorem moment_packing (he : ∀ z ∈ s, MeasurableSet (E z))
    (hb : ∀ t : Finset Tile, t ⊆ s → Packed t (frames Q r) 1 → Coarse.moment t U E 2 ≤ M) :
    Coarse.moment s U E 2 ≤ (spacing Q r:ℝ≥0∞)^4 * M := by
  let κ := Fin (spacing Q r) × Fin (spacing Q r)
  let F (c : κ) (z : Tile) := {y | y ∈ E z ∧ color Q r z = c}
  have hh (z : Tile) (_ : z ∈ s) : E z ⊆ ⋃ c, F c z :=
    fun _ hy => Set.mem_iUnion.mpr ⟨_,hy,rfl⟩
  have hm (c : κ) (z : Tile) (hz : z ∈ s) : MeasurableSet (F c z) :=
    (he z hz).inter (MeasurableSet.const _)
  have hf (c : κ) : Coarse.moment s U (F c) 2 ≤ M := by
    have hc : count s (F c) = count (s.filter (fun z => color Q r z = c)) E := by
      funext y
      simp only [count,points,F,Set.mem_ofPred_eq,Finset.filter_filter,and_comm]
    rw [Coarse.moment,hc]
    exact hb _ (Finset.filter_subset _ _) (color_packed _ _)
  refine (moment_union hh hm hf).trans_eq ?_
  simp only [κ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  ring

end Annulus

end Coordinates

end Response

end
end KPZ
