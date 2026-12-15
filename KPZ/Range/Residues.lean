module

public import KPZ.Range.Hits

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Gain MarkedRows
open Classical

variable {s : ℝ≥0} {L M T : ℕ} {x y z a b c j d : ℤ} {R : ℝ}

def residues (L : ℕ) (R : ℝ) :=
  Finset.Icc (0:ℤ) ⌊3*R⌋ ∪ Finset.Icc ((L:ℤ)-⌊3*R⌋) (L:ℤ)

theorem residues_card (L : ℕ) (hR : 1 ≤ R) :
    ((residues L R).card:ℝ) ≤ 8*R := by
  unfold residues
  apply le_trans (Nat.cast_le.mpr (Finset.card_union_le _ _))
  have hh := Int.floor_nonneg.mpr (show 0 ≤ 3*R by linarith)
  rw [Nat.cast_add,card_interval _ _ hh,card_interval _ _ (by omega),Int.cast_sub,Int.cast_zero]
  linarith only [Int.floor_le (3*R),hR]

theorem residue_bad (hL : 0 < L) (h₁ : c-⌊3*R⌋ ≤ d) (h₂ : d ≤ c+⌊3*R⌋)
    (hne : d/L ≠ c/(L:ℤ)) : c%(L:ℤ) ∈ residues L R := by
  have h₀ : (0:ℤ) < L := by exact_mod_cast hL
  have h₃ := Int.ediv_mul_add_emod c L
  have h₄ := (quotient_eq h₀).not.mp hne
  have h₅ := Int.emod_nonneg c h₀.ne'
  have h₆ := Int.emod_lt_of_pos c h₀
  rw [residues,Finset.mem_union,Finset.mem_Icc,Finset.mem_Icc]
  omega

def quotients (L M : ℕ) (c : ℤ) :=
  Finset.Icc (c/(L:ℤ)) (c/(L:ℤ)+(M:ℤ)/L+1)

theorem quotient_mem (hL : 0 < L) (c : ℤ) (m : Fin M) :
    (c+(m.val:ℤ))/(L:ℤ) ∈ quotients L M c := by
  have h₀ : (0:ℤ) < L := by exact_mod_cast hL
  refine Finset.mem_Icc.mpr ⟨Int.ediv_le_ediv h₀ (by omega),?_⟩
  apply le_trans (Int.ediv_le_ediv h₀ (show c+(m.val:ℤ) ≤ c+M by omega))
  rw [Int.add_ediv h₀.ne',Int.sign_eq_one_of_pos h₀]
  split <;> omega

theorem quotients_card (hL : 0 < L) (hM : L ≤ M) (c : ℤ) :
    ((quotients L M c).card:ℝ) ≤ 3*M/L := by
  have h₀ : (0:ℤ) < L := by exact_mod_cast hL
  have h₁ := Int.ediv_nonneg (Int.natCast_nonneg M) h₀.le
  have h₂ := Int.ediv_mul_le (M:ℤ) h₀.ne'
  have h₃ : (((M:ℤ)/L:ℤ):ℝ)*L ≤ M := by exact_mod_cast h₂
  have h₄ := Nat.cast_le (α := ℝ) |>.mpr hM
  rw [quotients,card_interval _ _ (by omega),le_div_iff₀ (by positivity : (0:ℝ) < L)]
  push_cast
  linarith only [h₃,h₄]

theorem count_bad (hL : 0 < L) (hM : L ≤ M) (hR : 1 ≤ R) (c : ℤ) (S : Finset (Fin M))
    (hs : ∀ m ∈ S, (c+(m.val:ℤ))%(L:ℤ) ∈ residues L R) :
    (S.card:ℝ) ≤ M*24*(R/L) := by
  let f := fun m : Fin M => ((c+(m.val:ℤ))/(L:ℤ),(c+(m.val:ℤ))%(L:ℤ))
  have hf : Function.Injective f := by
    intro i j he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have h₃ := Int.ediv_mul_add_emod (c+(i.val:ℤ)) L
    rw [h₁,h₂,Int.ediv_mul_add_emod] at h₃
    exact Fin.val_injective (Int.natCast_inj.mp (add_left_cancel h₃.symm))
  have h₁ : S.card ≤ ((quotients L M c) ×ˢ (residues L R)).card :=
    Finset.card_le_card_of_injOn f (fun m hm =>
      Finset.mem_product.mpr ⟨quotient_mem hL c m,hs m hm⟩) hf.injOn
  rw [Finset.card_product] at h₁
  apply le_trans (Nat.cast_le.mpr h₁)
  rw [Nat.cast_mul]
  exact (mul_le_mul (quotients_card hL hM c) (residues_card L hR) (Nat.cast_nonneg _)
    (by positivity)).trans_eq (by ring)

end
end KPZ.Range
