module

public import KPZ.BoxBounds.Fixed
public import KPZ.BoxBounds.Extension

@[expose] public section

namespace KPZ.BoxBounds

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open ClockPath Intervals HeightMoments Barrier Barrier.RealTime
noncomputable section

variable {n : ℕ} {a b c s u v : ℝ} {x y : ℤ} {w : ℝ → Slice} {B : Box}


variable {A T D r m : ℝ}

/-- A bounded pair at comparable duration, or an arbitrary vertical pair. -/
def Pair (T r m s : ℝ) (B : Box) (a b : ℝ) (x y : ℤ) : Prop :=
  x ∈ B ∧ y ∈ B ∧ s ≤ a ∧ a ≤ b ∧ b ≤ s+T*r ∧ b-a ≤ 2*r ∧
    (x = y ∨ r/2 ≤ b-a ∧ |(y:ℝ)-x| ≤ widthAt r m / 8)

def AllBound (T r m s : ℝ) (B : Box) (w : ℝ → Slice) (L : ℝ) : Prop :=
  ∀ a b : ℝ, ∀ x y : ℤ, Pair T r m s B a b x y → BoxBounds.Z w a b x y ≤ L

def AllReach (T r m s : ℝ) (B : Box) (w : ℝ → Slice) : Prop :=
  ∀ a b : ℝ, ∀ x y : ℤ, Pair T r m s B a b x y → Reach w a b x y

abbrev Test := (ℕ × ℕ) × ℤ × ℤ

open scoped Classical
def tests (T r m : ℝ) (B : Box) : Finset Test :=
  let J := Finset.range (⌊T*r⌋₊+1)
  insert ((0,0),0,0) (((J ×ˢ J) ×ˢ B ×ˢ B).filter (fun i => Near r m i.1.2 i.2.1 i.2.2))

theorem tests_nonempty (T r m : ℝ) (B : Box) : (tests T r m B).Nonempty :=
  ⟨_,Finset.mem_insert_self _ _⟩

theorem tests_near {i : Test} (hi : i ∈ tests T r m B) (hr : 1 ≤ r) :
    Near r m i.1.2 i.2.1 i.2.2 := by
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact ⟨by simp; linarith,Or.inl rfl⟩
  exact (Finset.mem_filter.mp hi).2

def count (T D : ℝ) := 1+(T+1)^2*D^2

theorem count_pos (T D : ℝ) : 0 < count T D :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem tests_card (hT : 0 ≤ T) (hr : 1 ≤ r) (hB : (B.card:ℝ) ≤ D*r) (m : ℝ) :
    ((tests T r m B).card:ℝ) ≤ count T D * r^4 := by
  let J := Finset.range (⌊T*r⌋₊+1)
  have hJ : ((J.card):ℝ) ≤ (T+1)*r := by
    rw [show J.card = ⌊T*r⌋₊+1 from Finset.card_range _,Nat.cast_succ]
    linarith only [hr,Nat.floor_le (mul_nonneg hT (zero_le_one.trans hr))]
  have hh : (tests T r m B).card ≤ ((J ×ˢ J) ×ˢ B ×ˢ B).card+1 := by
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_filter_le _ _))
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_succ,Finset.card_product,Finset.card_product,Finset.card_product,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  have he := mul_le_mul (mul_self_le_mul_self (Nat.cast_nonneg _) hJ)
    (mul_self_le_mul_self (Nat.cast_nonneg _) hB) (by positivity) (mul_self_nonneg _)
  unfold count
  linarith only [he,one_le_pow₀ hr (n := 4)]

theorem Pair.inside (h : Pair T r m s B a b x y) (hr : 8 ≤ r) (hab : 2 < b-a) :
    ∃ i n : ℕ, ((i,n),x,y) ∈ tests T r m B ∧ Inner a (s+i) b n := by
  obtain ⟨hx,hy,hsa,_,hbt,hub,hx'⟩ := h
  let i := ⌈a-s⌉₊
  let n := ⌊b-(s+i)⌋₊
  have hi : a ≤ s+i := by linarith only [Nat.le_ceil (a-s)]
  have hi' : s+i < a+1 := by linarith only [Nat.ceil_lt_add_one (sub_nonneg.mpr hsa)]
  have hn : s+i+n ≤ b := by linarith only [Nat.floor_le (show 0 ≤ b-(s+i) by linarith)]
  have hn' : b < s+i+n+1 := by linarith only [Nat.lt_floor_add_one (b-(s+i))]
  have hs : Near r m n x y := by
    refine ⟨by linarith only [hi,hn,hub],hx'.imp_right fun he => ⟨?_,he.2⟩⟩
    linarith only [he.1,hi',hn',hr]
  refine ⟨i,n,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_,hs⟩),
    hi,hi',hn,hn'⟩
  have hj : (i:ℝ) ≤ T*r := by linarith only [hn,hbt,Nat.cast_nonneg (α := ℝ) n]
  have hk : (n:ℝ) ≤ T*r := by linarith only [hn,hbt,Nat.cast_nonneg (α := ℝ) i]
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hj)),
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hk))⟩,Finset.mem_product.mpr ⟨hx,hy⟩⟩

end

end KPZ.BoxBounds
