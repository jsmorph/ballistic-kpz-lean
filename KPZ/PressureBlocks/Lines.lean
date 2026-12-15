module

public import KPZ.PressureBlocks.Speed
public import KPZ.Series

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Witness Real
open scoped Witness

variable {n k : ℕ} {D : Box} {w i j x y d : ℤ} {z a b C : ℝ} {S U : Set ℤ}

def LocalBound (n : ℕ) (w : ℤ) (z : ℝ) (C : ℝ := 1) :=
  ∀ (D : Box) (i j : ℤ), meanFree D n z (cell w i) (cell w j) ≤ factor C

def LineBound (n : ℕ) (l : ℤ) (z : ℝ) (b : ℝ := 4) :=
  ∀ (D : Box) (x y : ℤ), x+l = y ∨ y+l = x → meanFree D n z {x} {y} ≤ factor (-b)

theorem meanFree_mono {S' U' : Set ℤ} (hS : S ⊆ S') (hU : U ⊆ U') :
    meanFree D n z S U ≤ meanFree D n z S' U' := by
  apply lintegral_mono
  intro r
  apply free_le
  rintro m k ⟨t,ht,rfl,x,hx,y,hy,hl⟩
  exact Visit.weight ⟨t,ht,rfl,x,hS hx,y,hU hy,hl⟩ _

theorem LocalBound.from_line (h : LocalBound n w z C) (hw : 0 < w) (D : Box)
    (x j : ℤ) : meanFree D n z {x} (cell w j) ≤ factor C :=
  (meanFree_mono (Set.singleton_subset_iff.mpr (cell_index hw x)) Set.Subset.rfl).trans (h D _ j)

theorem LocalBound.to_line (h : LocalBound n w z C) (hw : 0 < w) (D : Box)
    (i x : ℤ) : meanFree D n z (cell w i) {x} ≤ factor C :=
  (meanFree_mono Set.Subset.rfl (Set.singleton_subset_iff.mpr (cell_index hw x))).trans (h D i _)

theorem LocalBound.chain (h : LocalBound n w z C) (hw : 0 < w) (hz : 0 ≤ z)
    (hz' : z*speed ≤ 1) {l : ℤ} (hl : 0 < l) (ha : LineBound n l z b)
    (hs : (∀ y ∈ cell w j, x+k*l ≤ y) ∨ (∀ y ∈ cell w j, y+k*l ≤ x)) :
    meanFree D n z {x} (cell w j) ≤ factor (C-(b-1)*k) := by
  induction k generalizing x with
  | zero => simpa using h.from_line hw D x j
  | succ k ih =>
    have h' : ∃ t, (x+l=t ∨ t+l=x) ∧ (∀ y ∈ cell w j, Intervenes x t y) ∧
        ((∀ y ∈ cell w j, t+k*l ≤ y) ∨ (∀ y ∈ cell w j, y+k*l ≤ t)) := by
      have h₀ : 0 ≤ (k:ℤ)*l := by positivity
      rcases hs with hs|hs
      · refine ⟨x+l,Or.inl rfl,?_,Or.inl ?_⟩
        all_goals
          intro y hy
          have hh := hs y hy
          rw [Nat.cast_succ,add_mul,one_mul] at hh
        · rw [Intervenes];omega
        omega
      refine ⟨x-l,Or.inr (sub_add_cancel _ _),?_,Or.inr ?_⟩
      all_goals
        intro y hy
        have hh := hs y hy
        rw [Nat.cast_succ,add_mul,one_mul] at hh
      · rw [Intervenes];omega
      omega
    obtain ⟨t,ht,hb,hu⟩ := h'
    have hcut := meanFree_cut (t := t) (S := {x}) D n hz
      (fun x' hx => by obtain rfl : x'=x := hx; exact hb)
    refine hcut.trans ((mul_le_mul_right (mul_le_mul' (ha D x t ht) (ih hu)) _).trans ?_)
    rw [← factor_add,← factor_add,Nat.cast_succ]
    exact factor_mono (by linarith)

theorem LocalBound.separated (h : LocalBound n w z C) (hw : 0 < w) (hz : 0 ≤ z)
    (hz' : z*speed ≤ 1) (hd : 0 < d) (ha : LineBound n (d*w) z b)
    (hs : i+1+k*d ≤ j ∨ j+1+k*d ≤ i) :
    meanFree D n z (cell w i) (cell w j) ≤ factor (1+2*C-(b-1)*k) := by
  obtain ⟨x,h₁,h₂⟩ : ∃ x, (∀ u ∈ cell w i, ∀ v ∈ cell w j, Intervenes u x v) ∧
      ((∀ y ∈ cell w j, x+k*(d*w) ≤ y) ∨ (∀ y ∈ cell w j, y+k*(d*w) ≤ x)) := by
    rcases hs with hs|hs
    · have ht := mul_le_mul_of_nonneg_right hs hw.le
      rw [add_mul,mul_assoc (k:ℤ)] at ht
      refine ⟨(i+1)*w,?_,Or.inl (fun y hy => ht.trans hy.1)⟩
      intro u hu v hv
      exact Or.inl ⟨hu.2.le,(le_add_of_nonneg_right (by positivity)).trans (ht.trans hv.1)⟩
    have ht := mul_le_mul_of_nonneg_right hs hw.le
    rw [add_mul,mul_assoc (k:ℤ)] at ht
    refine ⟨i*w,?_,Or.inr (fun y hy => (add_le_add_left hy.2.le _).trans ht)⟩
    intro u hu v hv
    exact Or.inr ⟨hv.2.le.trans ((le_add_of_nonneg_right (by positivity)).trans ht),hu.1⟩
  refine (meanFree_cut D n hz h₁).trans ((mul_le_mul_right
    (mul_le_mul' (h.to_line hw D i x) (h.chain hw hz hz' (mul_pos hd hw) ha h₂)) _).trans ?_)
  rw [← factor_add,← factor_add]
  exact factor_mono (by linarith)

theorem LocalBound.free_decay_with (h : LocalBound n w z C) (hC : 0 ≤ C) (hw : 0 < w) (hz : 0 ≤ z)
    (hz' : z*speed ≤ 1) (hd : 0 < d) (ha : LineBound n (d*w) z)
    (D : Box) (i j : ℤ) :
    meanFree D n z (cell w i) (cell w j) ≤
      factor (7+2*C-3*(1/(d:ℝ))*|(j:ℝ)-i|) := by
  by_cases he : i = j
  · subst j
    exact (h D _ _).trans (factor_mono (by simp; linarith))
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd₁ : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have he₁ : 1 ≤ |(j:ℝ)-i| := by
    rw [← Int.cast_sub,← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |j-i| by rw [abs_eq_max_neg];omega)
  let k := ⌊(|(j:ℝ)-i|-1)/d⌋₊
  have hk : (k:ℝ)*d ≤ |(j:ℝ)-i|-1 :=
    (le_div_iff₀ hd₀).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr he₁) hd₀.le))
  rw [← Int.cast_sub,← Int.cast_abs] at hk
  have hs : (k:ℤ)*d ≤ |j-i|-1 := by exact_mod_cast hk
  apply (h.separated hw hz hz' hd ha (k := k) (by rw [abs_eq_max_neg] at hs;omega : i+1+k*d ≤ j ∨ j+1+k*d ≤ i)).trans
  apply factor_mono
  have hh := (div_lt_iff₀ hd₀).mp (Nat.lt_floor_add_one ((|(j:ℝ)-i|-1)/d))
  field_simp
  unfold k
  linarith

theorem LocalBound.decay_with (h : LocalBound n w z C) (hC : 0 ≤ C) (hw : 0 < w) (hz : 0 ≤ z)
    (hz' : z*speed ≤ 1) (hd : 0 < d) (ha : LineBound n (d*w) z)
    (D : Box) (i j : ℤ) :
    meanFixed D n z (cell w i) (cell w j) ≤
      factor (7+2*C-3*(1/(d:ℝ))*|(j:ℝ)-i|) := by
  apply (meanFixed_le_free _ _ _ _ _).trans
  exact h.free_decay_with hC hw hz hz' hd ha D i j

theorem LocalBound.decay (h : LocalBound n w z) (hw : 0 < w) (hz : 0 ≤ z)
    (hz' : z*speed ≤ 1) (hd : 0 < d) (ha : LineBound n (d*w) z)
    (D : Box) (i j : ℤ) :
    meanFixed D n z (cell w i) (cell w j) ≤
      factor (9-3*(1/(d:ℝ))*|(j:ℝ)-i|) := by
  simpa only [show (7:ℝ)+2*1 = 9 by norm_num] using
    h.decay_with zero_le_one hw hz hz' hd ha D i j

end
end KPZ.PressureBlocks
