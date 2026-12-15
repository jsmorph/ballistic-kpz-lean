module

public import KPZ.RoadLower.Debit
public import KPZ.Road.Influence

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

open ProbabilityTheory
variable {ω η : Inputs}

def strip (D : Box) (h : ℤ) (n : ℕ) : Finset Point :=
  Finset.Ico h (h+n) ×ˢ D

def hits (D : Box) (h : ℤ) (n : ℕ) : Inputs → ℝ :=
  ∑ p ∈ strip D h n, occupied p

theorem hits_mean (Λ : ℕ) (D : Box) (h : ℤ) (n : ℕ) :
    (∫ ω, hits D h n ω ∂inputs Λ) = n*D.card*density Λ := by
  simp only [hits,Finset.sum_apply]
  rw [integral_finsetSum _ (fun p _ => (occupied_lp Λ p).integrable (by norm_num))]
  simp [occupied_mean,strip,Int.card_Ico]

theorem hit_allowance (hΛ : 0 < Λ)
    (hs : n*D.card*density Λ ≤ (Λ:ℝ)/4) (h : ℤ) :
    ∃ Y : Inputs → ℝ, Integrable Y (inputs Λ) ∧ (∫ ω, Y ω ∂inputs Λ) ≤ 1 ∧
      ∀ ω, 0 ≤ Y ω ∧ hits D h n ω ≤ (Λ:ℝ)/2+Y ω := by
  let μ := (n:ℝ)*D.card*density Λ
  let X := hits D h n
  have hX : MemLp X 2 (inputs Λ) := memLp_finsetSum' _ fun p _ => occupied_lp Λ p
  have hi := (hX.sub (memLp_const μ)).integrable_sq
  have hh : Var[X;inputs Λ] ≤ μ := by
    simpa [X,μ,hits,strip,Int.card_Ico] using variance_occupied Λ (strip D h n)
  rw [variance_eq_integral hX.aemeasurable,
    show (∫ ω, X ω ∂inputs Λ) = μ from hits_mean Λ D h n] at hh
  refine ⟨fun ω => (X ω-μ)^2/Λ,hi.div_const _,?_,?_⟩
  · rw [integral_div,div_le_iff₀ (by positivity),one_mul]
    exact hh.trans (hs.trans (by linarith [Nat.cast_nonneg (α := ℝ) Λ]))
  intro ω
  refine ⟨by positivity,?_⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  change (X ω-(Λ:ℝ)/2)*Λ ≤ _
  have he : μ ≤ (Λ:ℝ)/4 := hs
  linarith only [sq_nonneg (X ω-μ-(Λ:ℝ)/2),mul_le_mul_of_nonneg_right he (Nat.cast_nonneg Λ)]

theorem occupied_nonneg (p : Point) (ω : Inputs) : 0 ≤ occupied p ω := by
  unfold occupied
  split <;> norm_num

theorem visits_le_hits (D : Box) (h : ℤ) (n : ℕ) (X : ℤ → ℤ)
    (hx : ∀ i, h ≤ i → i < h+n → X i ∈ D) (ω : Inputs) :
    ∑ j ∈ Finset.range n, occupied (h+j,X (h+j)) ω ≤ hits D h n ω := by
  let f (j : ℕ) : Point := (h+j,X (h+j))
  have hi : Function.Injective f := by
    intro i j he
    have hh := congrArg Prod.fst he
    simpa [f] using hh
  have hs : (Finset.range n).image f ⊆ strip D h n := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have := Finset.mem_range.mp hi
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by simp [f],by simpa [f]⟩,
      hx _ (by simp) (by simpa [f])⟩
  rw [hits,Finset.sum_apply]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => occupied_nonneg p ω))
  rw [Finset.sum_image hi.injOn]


theorem unpaid (hv : 0 ≤ Penalty.v Λ)
    (hx : ∀ i, h ≤ i → i < h+n → X i ∈ D) (hu : ∀ i, |X (i+1)-X i| ≤ 1)
    (hp : ¬Paid D ω.1 X h n) :
    (Λ:ℝ) ≤ travel Λ ω.1 X h n + hits D h n ω := by
  obtain ⟨i,hi,hj,hb,he⟩ : ∃ i, h ≤ i ∧ i < h+n ∧ ω.1 i (X i) = false ∧ X (i+1) ≠ X i := by
    by_contra! hh
    exact hp fun i hi hj => ⟨hx _ hi hj,hu _,or_iff_not_imp_left.mpr (by simpa using hh i hi hj)⟩
  have hr : 0 ≤ Penalty.v Λ*(tau Λ:ℝ) := by positivity
  apply le_trans _ (add_le_add le_rfl (visits_le_hits D h n X hx ω))
  rw [travel,← Finset.sum_add_distrib]
  let j := (i-h).toNat
  have h₁ : j ∈ Finset.range n := Finset.mem_range.mpr (by unfold j; omega)
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => ?_) h₁)
  · rw [show h+j=i by unfold j; omega,stepCost_jump Λ _ _ he]
    simp only [Penalty.cost,pay,occupied,bit,hb,Bool.false_eq_true,ite_false,reduceCtorEq]
    linarith
  unfold stepCost Penalty.cost pay occupied bit
  cases direction (X (h+k)) (X (h+k+1)) <;> cases ω.1 (h+k) (X (h+k)) <;>
    simp only [Move.reward,Bool.false_eq_true,ite_false,ite_true,reduceCtorEq,
      Nat.cast_zero,Nat.cast_one] <;> linarith [Nat.cast_nonneg (α := ℝ) Λ]

end
end KPZ.RoadLower
