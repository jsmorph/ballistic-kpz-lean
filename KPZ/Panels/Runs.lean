module

public import KPZ.Panels.Coarse

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice

def span (l h : ℤ) := (h:ℝ) + 1 - l

def rowWins (i : ℤ) (M : ℕ) := Finset.Icc i (i+M-1)

def crowded (q : ℝ) (M : ℕ) (B : ℤ → Prop) (i : ℤ) :=
  q*M < ∑ j ∈ rowWins i M, bit (B j)

def burden (κ A : ℝ) (R M : ℕ) := (4*κ+2*A)*R*M

def fee (κ A ξ : ℝ) (R M : ℕ) := 8*ξ*R + burden κ A R M

variable {c : Setup} {J P R M : ℕ} {s l h k : ℤ} {ω : Inputs} {κ ξ A q : ℝ} {B : ℤ → Prop}

theorem real_count (hl : l ≤ h) : ((Finset.Icc l h).card:ℝ) = span l h := by
  rw [Int.card_Icc,span]
  have hx : (((h+1-l).toNat:ℤ):ℝ) = ((h+1-l:ℤ):ℝ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  simpa only [Int.cast_natCast,Int.cast_add,Int.cast_sub,Int.cast_one] using hx

theorem span_nonneg (hl : l ≤ h) : 0 ≤ span l h :=
  (real_count hl) ▸ Nat.cast_nonneg _

theorem card_rowWins (i : ℤ) (M : ℕ) : (rowWins i M).card = M := by
  rw [rowWins,Int.card_Icc]
  omega

theorem wins_upper (B : ℤ → Prop) (hl : l ≤ h) :
    ∑ i ∈ Finset.Icc l h, bit (B i) ≤ span l h := by
  refine (Finset.sum_le_card_nsmul _ _ (1:ℝ) (fun _ _ => bit_le _)).trans_eq ?_
  rw [nsmul_eq_mul,mul_one,real_count hl]

theorem run_count (B : ℤ → Prop) (hq : 0 ≤ q) (hm : 0 < M) (hl : l ≤ h) :
    ∑ i ∈ Finset.Icc l h, bit (B i) ≤ q*span l h + M +
      M*∑ i ∈ Finset.Icc l h, bit (crowded q M B i) := by
  suffices ∀ n : ℕ, ∀ l : ℤ, l ≤ h → h ≤ l+n →
      ∑ i ∈ Finset.Icc l h, bit (B i) ≤ q*span l h + M +
        M*∑ i ∈ Finset.Icc l h, bit (crowded q M B i) from
    this (h-l).toNat l hl (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hl hn
    have h₀ := span_nonneg hl
    have h₁ := Finset.sum_nonneg (s := Finset.Icc l h) (fun i _ => bit_nonneg (crowded q M B i))
    by_cases ht : h ≤ l+(M:ℤ)-1
    · have hx : span l h ≤ M := by
        unfold span
        exact_mod_cast (show h+1-l ≤ (M:ℤ) by omega)
      exact (wins_upper B hl).trans ((hx.trans (le_add_of_nonneg_left (mul_nonneg hq h₀))).trans
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h₁)))
    let k := l+(M:ℤ)-1
    have h₂ : l ≤ k := by unfold k; omega
    have h₃ : k < h := lt_of_not_ge ht
    have h₄ : span l k = M := by unfold k span; push_cast; ring
    have hv : span l h = span l k + span (k+1) h := by unfold span; push_cast; ring
    have hp : ∑ i ∈ Finset.Icc l k, bit (B i) ≤ q*M +
        M*∑ i ∈ Finset.Icc l k, bit (crowded q M B i) := by
      by_cases hb : crowded q M B l
      · have ht' := Finset.single_le_sum
          (fun i _ => bit_nonneg (crowded q M B i)) (Finset.mem_Icc.mpr ⟨le_refl l,h₂⟩)
        rw [bit_true hb] at ht'
        apply (wins_upper B h₂).trans
        rw [h₄]
        exact (le_mul_of_one_le_right (Nat.cast_nonneg _) ht').trans
          (le_add_of_nonneg_left (by positivity))
      · apply (le_of_not_gt hb).trans
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ => bit_nonneg _))
    have hh := ih (n-1) (by omega) (k+1) (by omega) (by unfold k; omega)
    rw [sum_cut _ h₂ h₃,sum_cut (fun i => bit (crowded q M B i)) h₂ h₃,hv,h₄]
    linarith only [hp,hh]

theorem floor_sum (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i) (hr : 0 < R) (hl : l ≤ h) :
    ∑ i ∈ Finset.Icc (l/(R:ℤ)) (h/(R:ℤ)), f i ≤ ∑ i ∈ Finset.Icc l h, f (i/R) := by
  let a (i : ℤ) := max l (i*(R:ℤ))
  let S := Finset.Icc (l/(R:ℤ)) (h/(R:ℤ))
  have hr' : 0 < (R:ℤ) := by exact_mod_cast hr
  have hx (i : ℤ) (hi : i ∈ S) : a i ∈ Finset.Icc l h ∧ a i/(R:ℤ) = i := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
    have hh := (Int.le_ediv_iff_mul_le hr').mp h₂
    have ht := Int.lt_ediv_add_one_mul_self l hr'
    have hu := mul_le_mul_of_nonneg_right h₁ hr'.le
    rw [Int.ediv_eq_iff_of_pos hr',Finset.mem_Icc]
    simp only [a,add_mul,one_mul] at ht ⊢
    omega
  have hi : Set.InjOn a (S:Set ℤ) := by
    intro i hi j hj he
    rw [← (hx i hi).2,← (hx j hj).2,he]
  have hs : S.image a ⊆ Finset.Icc l h := by
    intro x hx'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx'
    exact (hx i hi).1
  have ht := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => f (i/R)) hs
    (fun _ _ _ => hf _)
  rw [Finset.sum_image hi] at ht
  exact (Finset.sum_congr rfl fun i h => congrArg f (hx i h).2.symm).trans_le ht

theorem floor_length (hr : 0 < R) (l h : ℤ) :
    R*span (l/(R:ℤ)) (h/(R:ℤ)) ≤ span l h + 2*R := by
  have hr' : 0 < (R:ℤ) := by exact_mod_cast hr
  have h₁ := Int.lt_ediv_add_one_mul_self l hr'
  rw [add_mul,one_mul] at h₁
  have h₂ := Int.ediv_mul_le h hr'.ne'
  rw [mul_comm,span,span]
  exact_mod_cast (show (h/(R:ℤ)+1-l/(R:ℤ))*(R:ℤ) ≤ h+1-l+2*R by
    rw [sub_mul,add_mul,one_mul]
    omega)

end
end KPZ.Panels
