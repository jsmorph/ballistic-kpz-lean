module

public import KPZ.Lattice.Tour
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace KPZ.Lattice

open Penalty Real
open scoped Classical
noncomputable section

variable {a : ℝ}

theorem line_sum (ha : 0 < a) (hu : a ≤ 1) (z : ℤ) (S : Finset ℤ) :
    ∑ i ∈ S, exp (-a * ((i-z).natAbs:ℝ)) ≤ 3/a := by
  let f (j : ℤ) := exp (-a * (j.natAbs:ℝ))
  have h₀ : exp (-a) < 1 := exp_lt_one_iff.mpr (by linarith)
  have h := hasSum_geometric_of_lt_one (exp_pos _).le h₀
  have h' : HasSum f ((1-exp (-a))⁻¹ + (1-exp (-a))⁻¹ - f 0) := by
    apply HasSum.of_nat_of_neg
    · simpa [f,← exp_nat_mul,mul_comm] using h
    · simpa [f,← exp_nat_mul,mul_comm] using h
  have he : (1-exp (-a))⁻¹ ≤ 1+1/a := by
    rw [inv_le_iff_one_le_mul₀ (by linarith),exp_neg]
    field_simp
    linarith [add_one_le_exp a]
  have hs := h'.summable.sum_le_tsum (S.image fun i => i-z) (fun _ _ => (exp_pos _).le)
  rw [h'.tsum_eq,Finset.sum_image (fun i _ j _ e => sub_left_inj.mp e)] at hs
  apply hs.trans
  simp only [f,Int.natAbs_zero,Nat.cast_zero,mul_zero,exp_zero]
  rw [show 3/a = 3*(1/a) by ring]
  linarith [show 1 ≤ 1/a from (one_le_div ha).mpr hu]

theorem step_sum (ha : 0 < a) (hu : a ≤ 1) (z : Point) (S : Finset Point) :
    ∑ y ∈ S, exp (-a * step z y) ≤ (3/a)^2 := by
  let I := S.image Prod.fst
  let J := S.image Prod.snd
  have hi : S ⊆ I ×ˢ J :=
    fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => (exp_pos _).le)).trans
  rw [Finset.sum_product]
  simp only [step,Nat.cast_add,mul_add,exp_add,← Finset.mul_sum,← Finset.sum_mul]
  rw [sq]
  exact mul_le_mul (line_sum ha hu _ I) (line_sum ha hu _ J)
    (Finset.sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)

def candidates (S : Finset Point) (z : Point) (L k : ℕ) :=
  (S.powersetCard k).filter (Tour z L)

theorem card_step (S : Finset Point) (z : Point) (L k : ℕ) :
    (candidates S z L (k+1)).card ≤
      ∑ y ∈ S.filter (fun y => step z y ≤ L), (candidates S y (L-step z y) k).card := by
  let U (y : Point) := (candidates S y (L-step z y) k).image (insert y)
  have hs : candidates S z L (k+1) ⊆ (S.filter (fun y => step z y ≤ L)).biUnion U := by
    intro T hT
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hT
    obtain ⟨hb,hc⟩ := Finset.mem_powersetCard.mp hm
    cases hv with
    | empty => simp at hc
    | @cons _ y _ l T h hy hl =>
      rw [Finset.card_insert_of_notMem hy] at hc
      refine Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr
        ⟨hb (Finset.mem_insert_self _ _),by omega⟩,Finset.mem_image.mpr ⟨T,?_,rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨(Finset.subset_insert _ _).trans hb,by omega⟩,h.mono (by omega)⟩
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le))

theorem candidate_count (ha : 0 < a) (hu : a ≤ 1) (S : Finset Point) (z : Point) (L k : ℕ) :
    ((candidates S z L k).card:ℝ) ≤ exp (a*L) * ((3/a)^2)^k := by
  induction k generalizing z L with
  | zero =>
    have hs : candidates S z L 0 ⊆ {∅} := by
      intro T hT
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2)
    apply (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
    simp [one_le_exp_iff]
    positivity
  | succ k ih =>
    apply (Nat.cast_le.mpr (card_step S z L k)).trans
    rw [Nat.cast_sum]
    let T := S.filter fun y => step z y ≤ L
    have hh (y : Point) (hy : y ∈ T) :
        ((candidates S y (L-step z y) k).card:ℝ) ≤
          exp (a*L) * ((3/a)^2)^k * exp (-a * step z y) := by
      apply (ih y _).trans
      rw [Nat.cast_sub (Finset.mem_filter.mp hy).2,mul_sub,sub_eq_add_neg,
        exp_add,neg_mul]
      exact le_of_eq (by ring)
    apply (Finset.sum_le_sum hh).trans
    rw [← Finset.mul_sum,pow_succ _ k,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (step_sum ha hu z T) (by positivity)

end
end KPZ.Lattice
