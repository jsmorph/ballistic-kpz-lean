module

public import KPZ.Centered.Bounds
public import KPZ.PressureBlocks.Trip

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Barrier PressureBlocks

variable {n i j : ℕ} {P : Track} {D : Box} {ω ν : Sample n} {s t : ℝ≥0} {x y : ℤ}

def adjusted (P : Track) (s : ℝ≥0) (i j : ℕ) :=
  charge P i j + speed * ((s:ℝ)-1) * span i j

theorem adjusted_add (P : Track) (s : ℝ≥0) (i j k : ℕ) :
    adjusted P s i j + adjusted P s j k = adjusted P s i k := by
  unfold adjusted charge span
  ring

theorem adjusted_sum (P : Track) (s : ℝ≥0) (n : ℕ) :
    ∑ i : Fin n, adjusted P s i.val (i.val+1) = adjusted P s 0 n := by
  let f := fun j => adjusted P s 0 j
  have he (i : ℕ) : adjusted P s i (i+1) = f (i+1) - f i :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (adjusted_add P s 0 i (i+1)))
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1)-f i),Finset.sum_range_sub]
  simp [f,adjusted,charge,span]

theorem adjusted_leg (hp : Trip D (fun i => ω i D) P) (s : ℝ≥0) (hij : i ≤ j) (hj : j ≤ n) :
    ∃ k : ℕ, Leg (slab i j ω D) (P.site i) (P.site j) k ∧
      adjusted P s i j = speed*(((j-i:ℕ):ℝ≥0)*s:ℝ≥0) - k := by
  obtain ⟨k,hk,he⟩ := hp.leg hij hj
  refine ⟨k,hk,?_⟩
  rw [adjusted,he,span_eq hij,NNReal.coe_mul]
  ring

theorem leg_price {ω : Slice} {m : ℕ} (hd : FiniteDepth ω x) (hl : Leg (ω D) x y m) (t : ℝ≥0) :
    passageScore x y ω ≠ ⊥ ∧ Q0 t x y ω ≤ speed*t-m := by
  obtain ⟨k,hk,hkm⟩ := Intervals.score_above ((Reversal.score_threshold hd).mpr ⟨D,hl⟩)
  rw [Q0,score0_eq hk,hk]
  exact ⟨WithBot.coe_ne_bot,sub_le_sub_left (Nat.cast_le.mpr hkm) _⟩

theorem adjusted_step (hp : Trip D (fun i => ω i D) P) (s : ℝ≥0) (i : Fin n)
    (hd : FiniteDepth (ω i) (P.site i)) :
    passageScore (P.site i) (P.site (i.val+1)) (ω i) ≠ ⊥ ∧
      Q0 s (P.site i) (P.site (i.val+1)) (ω i) ≤ adjusted P s i (i.val+1) := by
  obtain ⟨k,hk,he⟩ := hp.2 i
  obtain ⟨hr,hl⟩ := leg_price hd hk s
  refine ⟨hr,hl.trans_eq ?_⟩
  unfold adjusted charge span
  rw [he]
  push_cast
  ring

theorem maximizing_track (hc : Coherent ω) (hr : passageScore 0 y (slab 0 n ω) ≠ ⊥)
    (ht : t = n*s) :
    ∃ D P, Trip D (fun i => ω i D) P ∧ P.site 0 = 0 ∧ P.site n = y ∧
      adjusted P s 0 n ≤ Q0 t 0 y (slab 0 n ω) := by
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp hr
  obtain ⟨B,w,p,he,hs⟩ := score_has_path hk.symm
  have ho : slab 0 n ω ∈ offer n 0 y (speed*n-k+1) :=
    ⟨B,k,⟨w,p,he,hs.ge⟩,by rw [NNReal.coe_natCast]; linarith⟩
  obtain ⟨D,P,hp,hx,hy,hq⟩ := trip_of_offer hc ho
  obtain ⟨l,_,hl⟩ := hp.leg (Nat.zero_le n) le_rfl
  rw [hl,span,Nat.cast_zero,sub_zero] at hq
  have hkl : k ≤ l := Nat.le_of_lt_succ (by
    exact_mod_cast (show (k:ℝ) < (l:ℝ) + 1 by linarith))
  refine ⟨D,P,hp,hx,hy,?_⟩
  rw [adjusted,hl,span,Nat.cast_zero,sub_zero,Q0,score0_eq hk.symm,ht,
    NNReal.coe_mul,NNReal.coe_natCast]
  linarith [show (k:ℝ) ≤ l from Nat.cast_le.mpr hkl]

theorem slab_congr {k : Fin n} (he : ∀ l, l ≠ k → ν l = ω l)
    (hij : i ≤ j) (hj : j ≤ n) (hk : j ≤ k.val ∨ k.val < i) :
    slab i j ν = slab i j ω := by
  unfold slab
  congr 1
  funext u
  have h : i+(j-i) ≤ n := by omega
  rw [part_apply h,part_apply h]
  apply he
  intro hf
  have := congrArg Fin.val hf
  simp only at this
  omega


theorem resampled_track (hc : Coherent ν) (hd : FiniteDepth (slab 0 n ν) 0)
    (hp : Trip D (fun i => ω i D) P) (hx : P.site 0 = 0) (hy : P.site n = y) (ht : t = n*s)
    (i : Fin n) (he : ∀ j, j ≠ i → ν j = ω j)
    (hr : passageScore (P.site i) (P.site (i.val+1)) (ν i) ≠ ⊥) :
    Q0 t 0 y (slab 0 n ν) ≤ adjusted P s 0 n +
      Q0 s (P.site i) (P.site (i.val+1)) (ν i) - adjusted P s i (i.val+1) := by
  obtain ⟨m,hm⟩ := WithBot.ne_bot_iff_exists.mp hr
  obtain ⟨A,w,p,hp',hw⟩ := score_has_path hm.symm
  obtain ⟨k,hk,h₁⟩ := adjusted_leg hp s (Nat.zero_le i.val) i.isLt.le
  obtain ⟨l,hl,h₂⟩ := adjusted_leg hp s (show i.val+1 ≤ n from i.isLt) le_rfl
  rw [hx,← slab_congr he (Nat.zero_le i.val) i.isLt.le (Or.inl le_rfl)] at hk
  rw [hy,← slab_congr he (show i.val+1 ≤ n from i.isLt) le_rfl
    (Or.inr (Nat.lt_succ_self _))] at hl
  have hℓ : Leg (slab 0 n ν (D ∪ A)) 0 y (k+m+l) := by
    rw [slab_add (Nat.zero_le (i.val+1)) i.isLt le_rfl,slab_succ (Nat.zero_le _) i.isLt]
    have ha : Leg (ν i A) (P.site i) (P.site (i.val+1)) m := ⟨w,p,hp',hw.ge⟩
    exact ((hk.mono ((slab_consistent hc (Nat.zero_le i.val) i.isLt.le).sublist
      Finset.subset_union_left)).append (ha.mono ((hc i).sublist Finset.subset_union_right))).append
      (hl.mono ((slab_consistent hc i.isLt le_rfl).sublist Finset.subset_union_left))
  refine (leg_price hd hℓ t).2.trans_eq ?_
  rw [← adjusted_add P s 0 (i.val+1) n,← adjusted_add P s 0 i.val (i.val+1),h₁,h₂,
    Q0,score0_eq hm.symm,ht]
  simp only [Nat.sub_zero,NNReal.coe_mul,NNReal.coe_natCast,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (show i.val+1 ≤ n from i.isLt)]
  ring

end
end KPZ.Centered
