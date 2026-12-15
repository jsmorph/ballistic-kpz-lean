module

public import KPZ.Response.ClockBK

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

theorem Sparse.of_le {B : Box} {u v : B → ℕ} (hv : Sparse v) (h : u ≤ v) : Sparse u := by
  have h' (i) (hi : u i ≠ 0) : v i ≠ 0 := Nat.ne_zero_of_lt ((Nat.pos_of_ne_zero hi).trans_le (h i))
  intro i hi
  obtain ⟨he,hs⟩ := hv i (h' i hi)
  exact ⟨le_antisymm ((h i).trans_eq he) (Nat.pos_of_ne_zero hi),fun j hj => hs j (h' j hj)⟩

theorem Regular.sum {J : Type} [Fintype J] {x : Input} {v : J → Input}
    (hx : Regular x) (hv : ∀ j, Regular (v j)) (h : (∑ j, v j) ≤ x) :
    Regular (∑ j, v j) := by
  constructor
  · intro n i
    funext k
    simp only [Finset.sum_apply,Coordinates.merge,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => congrFun ((hv j).merge n i) k
  · intro m B
    filter_upwards [hx.sparse m B] with n hn k
    exact (hn k).of_le (fun i => h (m,i.val) n k)

namespace Rings

variable {n : ℕ}

def simultaneous (A : Fin n → Set Input) : Set Input :=
  {x | ∃ v : Fin n → Input, (∀ i, Regular (v i) ∧ v i ∈ A i) ∧ (∑ i, v i) ≤ x}

theorem simultaneous_increasing (A : Fin n → Set Input) : Increasing (simultaneous A) := by
  rintro _ _ _ _ h ⟨v,hv,hx⟩
  exact ⟨v,hv,hx.trans h⟩

theorem simultaneous_bound (A : Fin n → Set Input) (h : ∀ i, Increasing (A i)) :
    law (simultaneous A) ≤ ∏ i, law (A i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    exact prob_le_one
  | succ n ih =>
    let B := fun i : Fin n => A i.succ
    have he : simultaneous A ≤ᵐ[law] pieces (A 0 ×ˢ simultaneous B) := by
      filter_upwards [regular] with x hx he
      obtain ⟨v,hv,hx'⟩ := he
      rw [Fin.sum_univ_succ] at hx'
      let w := fun i : Fin n => v i.succ
      have hw : (∑ i, w i) ≤ x := (le_add_of_nonneg_left zero_le).trans hx'
      exact ⟨(v 0,∑ i, w i),⟨(hv 0).2,w,fun i => hv i.succ,le_rfl⟩,(hv 0).1,
        hx.sum (v := w) (fun i => (hv i.succ).1) hw,hx'⟩
    rw [Fin.prod_univ_succ]
    exact (measure_mono_ae he).trans ((bk (h 0) (simultaneous_increasing B)).trans
      (mul_le_mul_right (ih B fun i => h i.succ) _))

theorem repeated {A : Set Input} (h : Increasing A) (n : ℕ) :
    law.real (simultaneous (fun _ : Fin n => A)) ≤ law.real A ^ n := by
  have hh := simultaneous_bound (fun _ : Fin n => A) (fun _ => h)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  exact (ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top _ _)) hh).trans_eq
    (ENNReal.toReal_pow _ _)

end Rings

end Coordinates

end Response

end
end KPZ
