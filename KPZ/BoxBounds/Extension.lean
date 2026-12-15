module

public import KPZ.BoxBounds.Clocks

@[expose] public section

namespace KPZ.BoxBounds

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open ClockPath Intervals HeightMoments Barrier Barrier.RealTime
noncomputable section

variable {n : ℕ} {a b c s u v : ℝ} {x y : ℤ} {w : ℝ → Slice} {B : Box}


variable {d : ℝ} {p q l : List ℕ}

theorem Reach.widen (hw : Regular w) (h : Reach w u v x y)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) : Reach w a b x y := by
  obtain ⟨D,hD⟩ := h
  exact ⟨D,hD.mono (read_sublist hw hau huv hvb D)⟩

theorem Z_le (w : ℝ → Slice) (hab : a ≤ b) (x y : ℤ) :
    Z w a b x y ≤ speed*(b-a) := by
  unfold Z
  exact (clipped_le _ _ _ _).trans_eq (by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab)])

def tally (w : ℝ → Slice) (a : ℝ) (B : Box) (p : List ℕ) (u : ℝ) :=
  earned p (read w a u B).length

theorem Z_bound (hab : a ≤ b) (hy : y ∈ B) (hp : Itinerary (read w a b B) x y p)
    (h : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      speed*(v-u) - (tally w a B p v - tally w a B p u) ≤ d) :
    Z w a b x y ≤ d := by
  apply PassageAt.bound
  refine ⟨B,p,⟨x,rfl,y,rfl,hy,?_⟩,?_⟩
  · simpa only [timeline,Real.coe_toNNReal _ (sub_nonneg.mpr hab),add_zero,
      add_sub_cancel] using hp
  intro u hu v hv huv
  have hu' := (cuts_sub _ hu).1
  have hv' := (cuts_sub _ hv).2
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hab)] at hv'
  simpa only [ledger,timeline,add_zero,add_sub_add_left_eq_sub,tally] using
    h (a+u) (a+v) (by linarith) (by linarith) (by linarith)

theorem tally_mono (hw : Regular w) (hau : a ≤ u) (huv : u ≤ v) :
    tally w a B p u ≤ tally w a B p v :=
  earned_mono p (read_sublist hw le_rfl hau huv B).length_le

private theorem tally_append (hw : Regular w) (hp : Itinerary (read w a s B) x x p)
    (hq : Itinerary (read w s c B) x y q) (has : a ≤ s) (hsu : s ≤ u) (huc : u ≤ c)
    (l : List ℕ) :
    tally w a B (p++q++l) u = p.sum + tally w s B q u := by
  have hlen : (read w a u B).length ≤ (p++q).length := by
    rw [List.length_append,hp.length,hq.length,← List.length_append,
      ← read_append hw has (hsu.trans huc)]
    exact (read_sublist hw le_rfl (has.trans hsu) huc B).length_le
  rw [tally,tally,earned_append hlen,read_append hw has hsu,List.length_append,← hp.length,
    earned,earned,List.take_length_add_append,List.sum_append,Nat.cast_add]

structure Inner (a s b : ℝ) (n : ℕ) : Prop where
  start : a ≤ s
  short : s < a+1
  stop : s+n ≤ b
  last : b < s+n+1

theorem Inner.ordered (h : Inner a s b n) : a ≤ b :=
  h.start.trans ((le_add_of_nonneg_right (Nat.cast_nonneg n)).trans h.stop)

private theorem Inner.round (h : Inner a s b n) (hau : a ≤ u) (hvb : v ≤ b)
    (huv : 2 < v-u) :
    ∃ i j : ℕ, i ≤ j ∧ j ≤ n ∧ u ≤ s+i ∧ s+j ≤ v ∧ v-u ≤ (j:ℝ)-i+2 := by
  let i := ⌈u-s⌉₊
  let j := ⌊v-s⌋₊
  have hi : u ≤ s+i := by linarith only [Nat.le_ceil (u-s)]
  have hi' : s+i ≤ u+1 := by
    rcases le_total (u-s) 0 with h₀|h₀
    · rw [show i = 0 from Nat.ceil_eq_zero.mpr h₀,Nat.cast_zero]
      linarith only [h.short,hau]
    linarith only [Nat.ceil_lt_add_one h₀]
  have hv : 0 ≤ v-s := by linarith only [h.short,hau,huv]
  have hj : s+j ≤ v := by linarith only [Nat.floor_le hv]
  have hj' : v < s+j+1 := by linarith only [Nat.lt_floor_add_one (v-s)]
  refine ⟨i,j,Nat.cast_le (α := ℝ) |>.mp (by linarith),?_,hi,hj,by linarith⟩
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt hv).mpr
  rw [Nat.cast_succ]
  linarith only [hvb,h.last]

private theorem inner_path (hw : Regular w) (h : Inner a s b n)
    (hp : Passage (blocks w s n) {x} {y} d) :
    Z w a b x y ≤ d + 2*speed := by
  obtain ⟨D,P,hP,hx,hy,hl⟩ := hp
  obtain ⟨q,hq,hf⟩ := (good_timeline hw s n 1).lift hP n le_rfl
  have hyD := hP.1 n le_rfl
  rw [Set.mem_singleton_iff] at hx hy
  rw [hy] at hyD
  simp only [timeline,add_zero,NNReal.coe_one,mul_one,hx,hy] at hq
  obtain ⟨p,hp,_⟩ := itinerary_of_leg (Leg.wait (read w a s D) x)
  obtain ⟨l,hL,_⟩ := itinerary_of_leg (Leg.wait (read w (s+n) b D) y)
  have hsn : s ≤ s+n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine Z_bound (p := p++q++l) h.ordered hyD ?_ ?_
  · rw [read_append hw (h.start.trans hsn) h.stop, read_append hw h.start hsn]
    exact (hp.append hq).append hL
  intro u v hu huv hv
  rcases le_or_gt (v-u) 2 with hh|hh
  · linarith only [tally_mono (B := D) (p := p++q++l) hw hu huv,
      mul_le_mul_of_nonneg_left hh speed_pos.le,hl.nonneg (Nat.zero_le _)]
  obtain ⟨i,j,hij,hj,hi,hj',he⟩ := h.round hu hv hh
  have hi' := tally_mono (B := D) (p := p++q++l) hw hu hi
  have hj'' := tally_mono (B := D) (p := p++q++l) hw
    (h.start.trans (le_add_of_nonneg_right (Nat.cast_nonneg j))) hj'
  have hstep (k : ℕ) (hk : k ≤ n) :=
    tally_append hw hp hq h.start (le_add_of_nonneg_right (Nat.cast_nonneg k))
      (add_le_add_right (Nat.cast_le.mpr hk) s) l
  rw [hstep i (hij.trans hj)] at hi'
  rw [hstep j hj] at hj''
  have hs := (hf _ _ hij hj).trans (hl _ _ (Nat.zero_le _) hij hj)
  simp only [ledger,timeline,NNReal.coe_one,mul_one,add_zero] at hs
  unfold tally at hi' hj'' ⊢
  linarith only [hi',hj'',hs,mul_le_mul_of_nonneg_left he speed_pos.le]

theorem Z_inner (hw : Regular w) (h : Inner a s b n) (x y : ℤ) :
    Z w a b x y ≤ cost {x} {y} (blocks w s n) + 2*speed := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let d := cost {x} {y} (blocks w s n)+ε
  have he : cost {x} {y} (blocks w s n) < d := lt_add_of_pos_right _ hε
  rcases le_total d (speed*n) with hd|hd
  · exact (inner_path hw h (passage_of_cost_lt he hd)).trans_eq (by unfold d;ring)
  have hl : b-a ≤ n+2 := by linarith only [h.short,h.last]
  unfold d at hd
  linarith only [hd,Z_le w h.ordered x y,mul_le_mul_of_nonneg_left hl speed_pos.le]

end

end KPZ.BoxBounds
