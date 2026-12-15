module

public import KPZ.Response.Sampling

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Trials

open scoped Classical

variable {M B : ℕ} {Ω : Type}

/-- The first B entries in each complete block of 2B decreasing radii. -/
def slot (M B : ℕ) (i : Fin (M/(2*B))) (j : Fin B) : Fin M :=
  ⟨i.val*(2*B)+j.val,by
    have hh := (Nat.mul_le_of_le_div _ _ _ i.isLt)
    rw [Nat.succ_mul] at hh
    omega⟩

theorem slot_gap {i i' : Fin (M/(2*B))} (h : i < i') (j j' : Fin B) :
    (slot M B i j).val + B ≤ (slot M B i' j').val := by
  have hh := Nat.mul_le_mul_right (2*B) (show i.val+1 ≤ i'.val from h)
  rw [Nat.succ_mul] at hh
  unfold slot
  dsimp only
  omega

theorem slot_injective (M B : ℕ) : Function.Injective (Function.uncurry (slot M B)) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  change slot M B i j = slot M B i' j' at h
  have := j.isLt
  rcases lt_trichotomy i i' with hi | rfl | hi
  · have := slot_gap hi j j'
    omega
  · unfold slot at h
    simp at h
    exact Prod.ext rfl (Fin.ext h)
  · have := slot_gap hi j' j
    omega

theorem misses_le (L : Fin M → Set Ω) (ω : Ω) (B : ℕ) :
    misses (fun i j => L (slot M B i j)) ω ≤ total (fun i => (L i)ᶜ) ω := by
  let s : Fin (M/(2*B)) × Fin B ↪ Fin M := ⟨_,slot_injective M B⟩
  let f := fun i => if ω ∈ (L i)ᶜ then 1 else 0
  have h : ∑ ij ∈ Finset.univ.map s, f ij ≤ ∑ i, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_map,Fintype.sum_prod_type] at h
  simp only [misses,total,Finset.card_filter]
  exact h

theorem block_frequency (L : Fin M → Set Ω) (ω : Ω) (hB : 0 < B) (hM : 8*B ≤ M)
    (hf : 10 * total (fun i => (L i)ᶜ) ω ≤ M) :
    4 * misses (fun i j => L (slot M B i j)) ω ≤ M/(2*B)*B := by
  have hh := Nat.lt_div_mul_add (a := M) (show 0 < 2*B by omega)
  rw [← mul_assoc,mul_comm (M/(2*B)) 2,mul_assoc] at hh
  have hk : 4 ≤ M/(2*B) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hkb := Nat.mul_le_mul_right B hk
  have := misses_le L ω B
  omega

end Trials

end Response

end
end KPZ
