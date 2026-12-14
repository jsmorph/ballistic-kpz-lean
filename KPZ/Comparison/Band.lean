module

public import KPZ.Comparison.Segment

@[expose] public section

namespace KPZ.Comparison

open Penalty
noncomputable section

def ticks (a b : ℝ) := Finset.Icc ⌈a⌉ ⌊b⌋

theorem mem_ticks {a b : ℝ} {x : ℤ} : x ∈ ticks a b ↔ a ≤ (x:ℝ) ∧ (x:ℝ) ≤ b := by
  rw [ticks,Finset.mem_Icc,Int.ceil_le,Int.le_floor]

theorem ticks_count {a b : ℝ} (h : 2 ≤ b-a) :
    (b-a)/2 ≤ ((ticks a b).card:ℝ) := by
  rw [ticks,Int.card_Icc]
  have he : (⌊b⌋:ℝ)+1-⌈a⌉ ≤ ((⌊b⌋+1-⌈a⌉).toNat:ℝ) := by
    exact_mod_cast Int.self_le_toNat (⌊b⌋+1-⌈a⌉)
  linarith [Int.lt_floor_add_one b,Int.ceil_lt_add_one a]

def columns (a b : Corner) := ticks (a.1+(b.1-a.1)/4) (b.1-(b.1-a.1)/4)

def line (a b : Corner) (x : ℤ) := a.2+(b.2-a.2)/(b.1-a.1)*(x-a.1)

def column (a b : Corner) (s : ℝ) (x : ℤ) :=
  ({x} : Finset ℤ) ×ˢ ticks (line a b x) (line a b x+s*(b.1-a.1)/16)

def band (a b : Corner) (s : ℝ) := (columns a b).biUnion (column a b s)

variable {a b : Corner} {s : ℝ} {z : Point}

theorem band_count (hh : 4 ≤ b.1-a.1) (hw : 32 ≤ s*(b.1-a.1)) :
    s*(b.1-a.1)^2/128 ≤ ((band a b s).card:ℝ) := by
  have hd : (columns a b : Set ℤ).PairwiseDisjoint (column a b s) := by
    intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro v hi hj
    exact hne ((Finset.mem_singleton.mp (Finset.mem_product.mp hi).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hj).1))
  have h₁ : (b.1-a.1)/4 ≤ ((columns a b).card:ℝ) := by
    apply le_trans _ (ticks_count (by linarith))
    linarith
  have h₂ (x : ℤ) : s*(b.1-a.1)/32 ≤ ((column a b s x).card:ℝ) := by
    rw [column,Finset.card_product,Finset.card_singleton,one_mul]
    apply le_trans _ (ticks_count (by linarith))
    linarith
  rw [band,Finset.card_biUnion hd,Nat.cast_sum]
  apply le_trans _ (Finset.sum_le_sum (fun x _ => h₂ x))
  rw [Finset.sum_const,nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (by linarith))
  exact le_of_eq (by ring)

theorem band_split (hh : a.1 < b.1) (hd : 0 < shape a b) (hs : s ≤ 1)
    (hz : z ∈ band a b s) :
    Inside a b z ∧ shape a b - s^2*(b.1-a.1)/8 ≤
      shape a (embed z) + shape (embed z) b := by
  obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨hz,hy⟩ := Finset.mem_product.mp hz
  obtain rfl := (Finset.mem_singleton.mp hz).symm
  obtain ⟨hx₁,hx₂⟩ := mem_ticks.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_ticks.mp hy
  unfold line at hy₁ hy₂
  obtain ⟨h₁,h₂,h₃,h₄,he⟩ := segment_split (sub_pos.mpr hh) hd hs
    (x := (z.1:ℝ)-a.1) (y := (z.2:ℝ)-a.2) (by linarith) (by linarith)
    (by linarith) (by linarith)
  refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,?_⟩
  simpa only [shape,embed,sub_sub_sub_cancel_right] using he

end
end KPZ.Comparison
