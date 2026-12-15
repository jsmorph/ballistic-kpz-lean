module

public import KPZ.Response.TimeSplit
public import KPZ.Response.LoopGain

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

abbrev Events := ℕ → ℤ → Set Input

/-- A positive step pays for an increasing event on disjoint rings.
Each other step either costs one unit or advances a panel. -/
def chain (B : Events) (R : ℕ) : ℕ → ℕ → ℤ → ℝ → Set Input
  | 0, _, _, T => { _x | T ≤ 1 }
  | n+1, i, j, T => if T ≤ 1 then Set.univ else
    ⋃ d : ↥(window 0 R),
      Rings.pieces (B i j ×ˢ chain B R n i (j+d.val) (T-1)) ∪
      chain B R n i (j+d.val) (T+1) ∪ chain B R n (i+1) (j+d.val) (T+1)

variable {B : Events} {R n i : ℕ} {j : ℤ} {T ε b : ℝ} {x : Input}

theorem chain_stop (h : T ≤ 1) : x ∈ chain B R n i j T := by
  cases n with
  | zero => exact h
  | succ => simp [chain,h]

theorem chain_step {d : ℤ} (hd : d ∈ window 0 R)
    (h : x ∈ Rings.pieces (B i j ×ˢ chain B R n i (j+d) (T-1)) ∨
      x ∈ chain B R n i (j+d) (T+1) ∨ x ∈ chain B R n (i+1) (j+d) (T+1)) :
    x ∈ chain B R (n+1) i j T := by
  rw [chain]
  split
  · exact Set.mem_univ _
  exact Set.mem_iUnion.mpr ⟨⟨d,hd⟩,or_assoc.mpr h⟩

theorem chain_increasing (B : Events) (R n i : ℕ) (j : ℤ) (T : ℝ) :
    Rings.Increasing (chain B R n i j T) := by
  induction n generalizing i j T with
  | zero => exact fun _ _ _ _ _ h => h
  | succ n ih =>
    intro x y hx hy h he
    rw [chain] at he ⊢
    by_cases ht : T ≤ 1
    · simp [ht]
    rw [ite_eq_right ht] at he ⊢
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp he
    refine Set.mem_iUnion.mpr ⟨d,?_⟩
    rcases hd with (⟨p,hp,hu,hv,hl⟩ | hd) | hd
    · exact Or.inl (Or.inl ⟨p,hp,hu,hv,hl.trans h⟩)
    · exact Or.inl (Or.inr (ih _ _ _ hx hy h hd))
    · exact Or.inr (ih _ _ _ hx hy h hd)

theorem chain_mono (B : Events) (R i : ℕ) (j : ℤ) (T : ℝ) :
    Monotone (fun n => chain B R n i j T) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing i j T with
  | zero => exact fun _ h => chain_stop h
  | succ n ih =>
    intro x he
    rw [chain] at he
    split at he
    next ht => exact chain_stop ht
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp he
    apply chain_step d.property
    rcases hd with (⟨p,⟨hu,hv⟩,hp,hq,hl⟩ | hd) | hd
    · exact Or.inl ⟨p,⟨hu,ih _ _ _ hv⟩,hp,hq,hl⟩
    · exact Or.inr (Or.inl (ih _ _ _ hd))
    · exact Or.inr (Or.inr (ih _ _ _ hd))

theorem chain_bound (hb : 0 ≤ b) (he : 0 ≤ ε)
    (hf : (2*(R:ℝ)+1) * (ε*exp b + 2*exp (-b)) ≤ 1)
    (hi : ∀ i j, Rings.Increasing (B i j)) (hm : ∀ i j, law.real (B i j) ≤ ε)
    (n i : ℕ) (j : ℤ) (T : ℝ) : law.real (chain B R n i j T) ≤ exp (b*(1-T)) := by
  induction n generalizing i j T with
  | zero =>
    by_cases ht : T ≤ 1
    · exact measureReal_le_one.trans (one_le_exp (mul_nonneg hb (sub_nonneg.mpr ht)))
    rw [show chain B R 0 i j T = ∅ by ext; simp [chain,ht],measureReal_empty]
    exact (exp_pos _).le
  | succ n ih =>
    rw [chain]
    split
    next ht => exact measureReal_le_one.trans (one_le_exp (mul_nonneg hb (sub_nonneg.mpr ht)))
    apply (measureReal_iUnion_fintype_le _).trans
    refine (Finset.sum_le_sum (g := fun _ => (ε*exp b + 2*exp (-b)) * exp (b*(1-T)))
      fun d _ => ?_).trans ?_
    · apply (measureReal_union_le _ _).trans
      apply (add_le_add (measureReal_union_le _ _) (ih _ _ _)).trans
      have h := (Rings.bk_real (hi i j)
        (chain_increasing B R n i (j+d.val) (T-1))).trans
          (mul_le_mul (hm i j) (ih _ _ _) measureReal_nonneg he)
      apply (add_le_add_left (add_le_add h (ih _ _ _)) _).trans
      rw [show b*(1-(T-1)) = b+b*(1-T) by ring,
        show b*(1-(T+1)) = -b+b*(1-T) by ring,exp_add,exp_add]
      exact le_of_eq (by ring)
    · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,window_card,
        nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,← mul_assoc]
      exact mul_le_of_le_one_left (exp_pos _).le hf

def chains (B : Events) (R i : ℕ) (j : ℤ) (T : ℝ) : Set Input :=
  ⋃ n : ℕ, chain B R n i j T

theorem chains_bound (hb : 0 ≤ b) (he : 0 ≤ ε)
    (hf : (2*(R:ℝ)+1) * (ε*exp b + 2*exp (-b)) ≤ 1)
    (hi : ∀ i j, Rings.Increasing (B i j)) (hm : ∀ i j, law.real (B i j) ≤ ε)
    (i : ℕ) (j : ℤ) (T : ℝ) : law.real (chains B R i j T) ≤ exp (b*(1-T)) := by
  apply ENNReal.toReal_le_of_le_ofReal (exp_pos _).le
  rw [chains,(chain_mono B R i j T).measure_iUnion]
  exact iSup_le fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (exp_pos _).le).mpr (chain_bound hb he hf hi hm n i j T)

end Band

end Coordinates

end Response

end
end KPZ
