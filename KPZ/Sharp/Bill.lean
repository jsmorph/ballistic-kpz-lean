module

public import KPZ.Sharp.Meet

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

def bill (g : Grid) (c : Setup) (i j k : ℤ) (A B : ℝ) (ω : Inputs) :=
  ∑ r ∈ Finset.Ico i j, edge g c r k A B ω

variable {g : Grid} {c : Setup} {ω : Inputs} {i j k r : ℤ}
  {a b v : Vertex} {X : ℤ → ℤ} {A B : ℝ}

theorem bill_split (g : Grid) (c : Setup) (k : ℤ) (A B : ℝ) (ω : Inputs)
    (h : i ≤ j) (h' : j ≤ r) :
    bill g c i r k A B ω = bill g c i j k A B ω + bill g c j r k A B ω := by
  unfold bill
  rw [← Finset.Ico_union_Ico_eq_Ico h h',
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]

theorem bill_bound (g : Grid) (c : Setup) (k : ℤ) (A B : ℝ) (ω : Inputs) (h : i ≤ j) :
    bill g c i j k A B ω ≤ ((j:ℝ)-i)*A := by
  apply (Finset.sum_le_sum (fun r _ => edge_le g c r k A B ω)).trans
  rw [Finset.sum_const,nsmul_eq_mul,Int.card_Ico,← Int.cast_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr h),Int.cast_sub]

theorem bill_unit (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) (ω : Inputs) :
    bill g c i (i+1) k A B ω = edge g c i k A B ω := by
  have he : Finset.Ico i (i+1) = {i} := by
    ext j
    rw [Finset.mem_Ico,Finset.mem_singleton]
    omega
  rw [bill,he,Finset.sum_singleton]

theorem use_link (hx : steps X) (hu : Through X a) (hv : Through X b)
    (ha : OnWall c i ω a) (hb : OnWall c (i+1) ω b)
    (h₀ : 0 ≤ a.height) (ht : a.height ≤ b.height) (h : Coherent g c X k a b) (A B : ℝ) :
    edge g c i k A B ω ≤ debit c X ω (labelAt c (i+1) b ω) -
      debit c X ω (labelAt c i a ω) ∨ edge g c i k A B ω ≤ -B := by
  obtain ⟨w,hw,hw'⟩ := debit_follows hx c ω (a := labelAt c i a ω) (b := labelAt c (i+1) b ω)
    hu hv h₀ ht
  have hl : Link g c i k ω a b (debit c X ω (labelAt c (i+1) b ω) -
      debit c X ω (labelAt c i a ω)) w := by
    refine ⟨ha,hb,hw,?_⟩
    exact fun v hv => h v (hw' _ hv) (hw.between hv).1 (hw.between hv).2
  exact (le_max_iff.mp (hl.le A B)).symm

theorem bill_or_loss (hg : FrameAt g c) (hx : steps X) (hu : Through X a) (ha : OnWall c i ω a)
    (h₀ : 0 ≤ a.height) (hA : 0 ≤ A) (B : ℝ) (hi : i < j)
    (hv : Through X b) (hb : OnWall c j ω b) (ht : a.height ≤ b.height)
    (h : Coherent g c X k a b) :
    bill g c i j k A B ω ≤ debit c X ω (labelAt c j b ω) - debit c X ω (labelAt c i a ω) ∨
    bill g c i j k A B ω + B ≤ ((j:ℝ)-i)*A := by
  induction j using Int.inductionOn' (b := i+1) generalizing b with
  | zero =>
    rw [bill_unit,Int.cast_add,Int.cast_one]
    exact (use_link hx hu hv ha hb h₀ ht h A B).imp_right (fun h' => by linarith only [h',hA])
  | pred j hj _ => omega
  | succ j hj ih =>
    have h' : i < j := by omega
    obtain ⟨v,hw,hw',hl,hr⟩ := meet_between hg hx h' (by omega : j < j+1) hu hv ha hb ht h
    have hf := ih h' hw hw' hl (fun x hx h₁ h₂ => h x hx h₁ (h₂.trans hr))
    have he := use_link hx hw hv hw' hb (h₀.trans hl) hr
      (show Coherent g c X k v b from fun x hx h₁ h₂ => h x hx (hl.trans h₁) h₂) A B
    rw [bill_split _ _ _ _ _ _ h'.le (by omega : j ≤ j+1),bill_unit,Int.cast_add,Int.cast_one]
    rcases he with he|he
    · rcases hf with hf|hf
      · left; linarith only [hf,he]
      right
      linarith only [hf,edge_le g c j k A B ω]
    right
    linarith only [he,hA,bill_bound g c k A B ω h'.le]

end
end KPZ.Sharp
