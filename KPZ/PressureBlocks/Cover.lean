module

public import KPZ.PressureBlocks.Failure

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Barrier

def Short (S : Set ℤ) (W : ℝ) : Prop :=
  ∃ x : ℤ, ∀ y ∈ S, (x:ℝ) ≤ y ∧ (y:ℝ) ≤ x+W

variable {δ W : ℝ} {S U : Set ℤ} {n m h H : ℕ}

theorem short_cell {w : ℤ} (hw : (w:ℝ) ≤ W) (i : ℤ) : Short (cell w i) W := by
  refine ⟨i*w,?_⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := hy
  refine ⟨by exact_mod_cast h₁,?_⟩
  have h : (y:ℝ) < ((i+1)*w:ℤ) := by exact_mod_cast h₂
  rw [add_mul,one_mul,Int.cast_add] at h
  exact h.le.trans (add_le_add le_rfl hw)

theorem short_singleton (hW : 0 ≤ W) (x : ℤ) : Short {x} W := by
  refine ⟨x,?_⟩
  simp [hW]

def count (δ : ℝ) : ℕ := ⌊1/δ⌋₊ + 1

theorem lt_count (hδ : 0 < δ) (hW : 0 < W) (hm : m*(δ*W) ≤ W) : m < count δ := by
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  rw [le_div_iff₀ hδ]
  apply le_of_mul_le_mul_right _ hW
  rw [one_mul,mul_assoc]
  exact hm

structure Anchors (S : Set ℤ) (W : ℝ) (N : ℕ) where
  move : ℤ → ℤ
  sets : Fin N → Set ℤ
  close : ∀ x ∈ S, |(move x : ℝ)-x| ≤ W
  cover : ∀ x ∈ S, ∃ i, move x ∈ sets i

theorem Short.anchors (h : Short S W) (hW : 0 < W) (hδ : 0 < δ) :
    ∃ X : Anchors S (δ*W) (count δ), ∀ i, ∃ x, X.sets i = {x} := by
  obtain ⟨x,hx⟩ := h
  let k := fun y : ℤ => ⌊((y:ℝ)-x)/(δ*W)⌋₊
  let D := fun i : ℕ => ⌈(x:ℝ)+i*(δ*W)⌉
  have hp := mul_pos hδ hW
  have hk (y) (hy : y ∈ S) : k y * (δ*W) ≤ (y:ℝ)-x := by
    exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (hx _ hy).1) hp.le))
  refine ⟨⟨fun y => D (k y),fun i => {D i},?_,?_⟩,fun i => ⟨D i,rfl⟩⟩
  · intro y hy
    have hs := hk y hy
    have h' := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (((y:ℝ)-x)/(δ*W)))
    change (y:ℝ)-x < ((k y : ℝ)+1)*(δ*W) at h'
    have hd : D (k y) ≤ y := Int.ceil_le.mpr (by linarith)
    have hd' : (D (k y) : ℝ) ≤ y := by exact_mod_cast hd
    rw [abs_of_nonpos (sub_nonpos.mpr hd')]
    have he : (x:ℝ)+k y*(δ*W) ≤ D (k y) := Int.le_ceil _
    linarith
  · intro y hy
    exact ⟨⟨k y,lt_count hδ hW ((hk y hy).trans (by linarith [(hx y hy).2]))⟩,rfl⟩

def freeAnchors (S : Set ℤ) (hW : 0 ≤ W) : Anchors S W 1 where
  move := id
  sets _ := S
  close x hx := by simpa
  cover x hx := ⟨0,hx⟩

theorem shift_link (hh : h+n ≤ H) (S U : Set ℤ) (r : ℝ) :
    (grid 1 n).real (link (block 0 n S) (block 0 n U) r) ≤
      (grid 1 H).real (link (block h n S) (block h n U) r) := by
  have hm := link_measurable (n := n) (B := block 0 n U)
    (fun b hb => (hb.1.2.trans (Nat.zero_add n).le)) (block 0 n S) r
  rw [← (part_grid 1 hh).measureReal_preimage hm.nullMeasurableSet]
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨⟨i,x⟩,⟨hi,hx⟩,⟨j,y⟩,⟨hj,hy⟩,hij,D,k,hl,hk⟩
  simp only [Set.mem_Icc,Nat.zero_add] at hi hj
  change i ≤ j at hij
  refine ⟨(h+i,x),⟨⟨Nat.le_add_right _ _,Nat.add_le_add_left hi.2 _⟩,hx⟩,
    (h+j,y),⟨⟨Nat.le_add_right _ _,Nat.add_le_add_left hj.2 _⟩,hy⟩,
    Nat.add_le_add_left hij _,D,k,?_,?_⟩
  · have he : part i (j-i) (part h n ω) = part (h+i) (j-i) ω := by
      funext a
      rw [part_apply (by omega),part_apply hh,part_apply (by omega)]
      simp [Nat.add_assoc]
    change Leg (slab (h+i) (h+j) ω D) x y k
    rw [slab,Nat.add_sub_add_left,← he]
    exact hl
  · simpa only [Nat.add_sub_add_left]


theorem link_strict {i j : ℕ} {u : ℝ} {ω : Sample H} (hu : 0 ≤ u)
    (h : ω ∈ link (level i S) (level j U) (-u)) : i < j := by
  obtain ⟨⟨i',x⟩,⟨hi,_⟩,⟨j',y⟩,⟨hj,_⟩,hle,D,k,⟨p,hp,_,hk⟩,hc⟩ := h
  change i' = i at hi
  change j' = j at hj
  subst i' j'
  refine lt_of_le_of_ne hle ?_
  intro h
  subst j
  change Path (slab i i ω D) x p at hp
  rw [slab_zero] at hp
  cases hp
  have : k = 0 := Nat.eq_zero_of_le_zero hk
  simp [this,hu.not_gt] at hc

theorem link_cover {I J : Type} [Fintype I] [Fintype J]
    {A B : Set Node} {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (f : I → ℕ) (g : J → ℕ) (X : I → Set ℤ) (Y : J → Set ℤ)
    (ha : ∀ a ∈ A, ∃ i, a ∈ level (f i) (X i))
    (hb : ∀ b ∈ B, ∃ j, b ∈ level (g j) (Y j))
    (hB : ∀ b ∈ B, b.1 ≤ H)
    (h : ∀ i j, f i < g j → g j ≤ H →
      (clocks (g j-f i:ℕ)).real (offers (g j-f i:ℕ) (X i) (Y j) (-u)) ≤ p) :
    (grid 1 H).real (link A B (-u)) ≤ (Fintype.card (I × J) : ℝ)*p := by
  let E (k : I × J) : Set (Sample H) :=
    if f k.1 < g k.2 ∧ g k.2 ≤ H then
      link (level (f k.1) (X k.1)) (level (g k.2) (Y k.2)) (-u)
    else ∅
  have he (k : I × J) : (grid 1 H).real (E k) ≤ p := by
    dsimp only [E]
    split
    · next hk =>
        rw [level_offer hk.1.le hk.2]
        exact h _ _ hk.1 hk.2
    simpa only [measureReal_empty]
  apply le_trans (b := (grid 1 H).real (⋃ k, E k))
  · apply measureReal_mono _ (measure_ne_top _ _)
    rintro ω ⟨a,ha',b,hb',hω⟩
    obtain ⟨i,hi⟩ := ha a ha'
    obtain ⟨j,hj⟩ := hb b hb'
    have hw : ω ∈ link (level (f i) (X i)) (level (g j) (Y j)) (-u) := ⟨a,hi,b,hj,hω⟩
    have hg : b.1 = g j := hj.1
    apply Set.mem_iUnion.mpr
    exact ⟨(i,j),by simpa only [E,ite_eq_left (show f i < g j ∧ g j ≤ H
      from ⟨link_strict hu hw,hg ▸ hB b hb'⟩)]⟩
  apply (measureReal_iUnion_fintype_le _).trans
  apply (Finset.sum_le_sum (fun k _ => he k)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]


def roundTime (h i : ℕ) := (i-h)/h*h

theorem roundTime_le {i : ℕ} (hi : h ≤ i) :
    roundTime h i + h ≤ i := by
  unfold roundTime
  have := Nat.div_mul_le_self (i-h) h
  omega

theorem roundTime_ge {i : ℕ} (hh : 0 < h) :
    i ≤ roundTime h i + 2*h := by
  unfold roundTime
  have ht := Nat.mod_add_div (i-h) h
  rw [Nat.mul_comm h] at ht
  have := Nat.mod_lt (i-h) hh
  omega

theorem roundTime_count {t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hh : δ*t ≤ h)
    (hn : (n:ℝ) ≤ t) {i : ℕ} (hi : i ≤ h+n) :
    (i-h)/h < count δ := by
  have he : roundTime h i ≤ n := (Nat.div_mul_le_self _ _).trans (by omega)
  have h' : ((i-h)/h:ℕ)*(h:ℝ) ≤ t := (Nat.cast_mul _ _).symm.le.trans ((Nat.cast_le.mpr he).trans hn)
  exact lt_count hδ ht ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans h')

end
end KPZ.PressureBlocks
