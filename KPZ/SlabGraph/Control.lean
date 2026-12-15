module

public import KPZ.SlabGraph.Graph
public import KPZ.SlabGraph.Concentration

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open Barrier
variable {m : ℕ} {ω : Slice}

open MarkedRows
variable {h z : ℤ}

variable {d : Fin n → ℤ}

def coarse (s : ℕ) (d : Fin n → ℤ) (i : ℕ) : ℤ := ⌊(place 0 d i:ℝ) / s⌋

private theorem interval (hs : 0 < (s:ℝ)) (d : Fin n → ℤ) (i : ℕ) :
    (coarse s d i:ℝ)*s ≤ place 0 d i ∧ (place 0 d i:ℝ) ≤ (coarse s d i + 1:ℝ)*s :=
  ⟨(le_div_iff₀ hs).mp (Int.floor_le _),((div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)).le⟩

theorem site (hs : 0 < (s:ℝ)) (d : Fin n → ℤ) (i : ℕ) (h : ℤ) :
    place h d i ∈ band ((h:ℝ)+coarse s d i*s) s := by
  have he : place h d i = h + place 0 d i := by simp [place]
  rw [mem_band,he,Int.cast_add,abs_le]
  constructor <;> linarith [interval hs d i]

theorem coarse_route (hs : 0 < (s:ℝ)) (hb : b < 1) (hd : d ∈ routes n s b x) :
    Route n (coarse s d) := by
  refine ⟨by simp [coarse],fun i hi => ?_⟩
  let j : Fin n := ⟨i,hi⟩
  have hj := abs_le.mp ((mem_routes.mp hd).1 j)
  have he : (place 0 d (i+1):ℝ) = place 0 d i + (d j:ℝ) := by
    exact_mod_cast place_step 0 d j
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hs <;>
    linarith only [hj,he,interval hs d i,interval hs d (i+1),mul_le_of_le_one_left hs.le hb.le]

def base (s : ℕ) (a : ℝ) (h : ℤ) (d : Fin n → ℤ) (i : Fin n) :=
  1 + reference s a (place h d i.val) (place h d (i.val+1))

private theorem bill_controls (hC : 1 ≤ C) (hq : 8 ≤ q) (ha : 0 < a) (he : 0 < ε)
    (hs : 0 < (s:ℝ)) (hd : d ∈ routes n s b x) (m : ℕ) (h : ℤ) (ω : Sample n) (i : Fin n) :
    let U := marks s m a b q ε C h ω i (coarse s d i.val)
    (-(C*U) ≤ bill s m a h d i (ω i) ∧
      (|(d i:ℝ)| ≤ widthAt s a/8 → bill s m a h d i (ω i) ≤ C*U)) ∧
    |1+bill s m a h d i (ω i) - base s a h d i| ≤ ε*allowance q (base s a h d i) U := by
  have hj : (place h d (i.val+1):ℝ) - place h d i.val = d i := by
    rw [place_step,Int.cast_add,add_sub_cancel_left]
  have hh := mark_controls hC hq ha he (site hs d i.val h)
    (hj ▸ (mem_routes.mp hd).1 i : |(place h d (i.val+1):ℝ) - place h d i.val| ≤ b*s) m (ω i)
  rw [hj] at hh
  simp only [base,add_sub_add_left_eq_sub]
  exact hh

theorem prices (hC : 1 ≤ C) (hq : 8 ≤ q) (ha : 0 < a) (he : 0 < ε)
    (hs : 0 < (s:ℝ)) (hb : b < 1) (hb' : 2 ≤ b*s) (hw : 16 ≤ widthAt s a)
    (hn : 1 ≤ n) (hx : Direction n s a b x) (m : ℕ) (h : ℤ) :
    Prices q ε C (marks s m a b q ε C h) (value n s m a b h x) := by
  obtain ⟨d₀,hd₀,hd₁⟩ := straight hn hb' hw hx
  refine ⟨fun i ω η hi => by ext z; simp only [marks,hi],?_,?_⟩
  · intro ω
    refine ⟨_,coarse_route hs hb hd₀,(value_le hd₀ h ω).trans ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (bill_controls hC hq ha he hs hd₀ m h ω i).1.2 (hd₁ i)
  intro ω
  obtain ⟨d,hd,hd'⟩ := attained ⟨d₀,hd₀⟩ h ω m a
  have hh := bill_controls hC hq ha he hs hd m h
  refine ⟨_,base s a h d,coarse_route hs hb hd,fun i =>
    add_nonneg zero_le_one (reference_nonneg ha _ _ _),?_,?_,?_⟩
  · rw [hd',Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => (hh ω i).1.1
  · have hl (i : Fin n) : base s a h d i ≤ 1 + bill s m a h d i (ω i) +
        ε * allowance q (base s a h d i) (marks s m a b q ε C h ω i (coarse s d i.val)) := by
      linarith only [(abs_le.mp (hh ω i).2).1]
    rw [hd']
    simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i)
  · intro i η hi
    apply (sub_le_sub (value_le hd h η) hd'.ge).trans
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · linarith only [(abs_le.mp (hh ω i).2).1,(abs_le.mp (hh η i).2).2]
    · intro j _ hj
      rw [hi j hj,sub_self]
    · simp

end

end KPZ.SlabGraph
