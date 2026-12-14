module

public import KPZ.Witness.Marks
public import KPZ.Support.Contact

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

def middle (b : ℝ) := (slopePlus b + slopeMinus b) / 2
def gap (b : ℝ) := (slopeMinus b - slopePlus b) / 2
def eta (b : ℝ) := min 1 (gap b / 4)

structure Grid where
  b : ℝ
  s : ℝ
  L : ℕ
  d : ℕ
  hb : |b| < 1
  hs : 3 ≤ s
  hL : 0 < L
  hd : 0 < d

namespace Grid

variable (G : Grid)

def span := G.L*G.d
def time (j : ℕ) := (j : ℝ) / G.d
def rel (a : ℕ) (x : ℤ) := (x : ℝ) - G.b * G.time a
def shift (w : List Mark) := (net w : ℝ) - G.b * G.time w.length
def fee (m : ℝ) (p : Mark) :=
  (profile G.b - m*G.b) / G.d + m*disp p.play - score p.play
def idx (a : ℕ) (x : ℤ) : Label := (↑(a / G.span),⌊G.rel a x / G.s⌋)
def base (z : Label) := z.1.toNat * G.L
def tick (z : Label) := G.base z * G.d
def axis (z : Label) := z.2 * G.s
def center (z : Label) (n : ℕ) := ⌊G.b*n + G.axis z⌋

structure Fine (K r : ℝ) : Prop where
  one : 1 ≤ r
  slope : |middle G.b| ≤ r
  exit : 2*r ≤ gap G.b * G.s
  score : 3*r + 4*|middle G.b| * G.s ≤ K*G.s
  plus : 4*(profile G.b - slopePlus G.b * G.b) ≤ r
  minus : 4*(profile G.b - slopeMinus G.b * G.b) ≤ r

theorem Fine.pos {G : Grid} {K r : ℝ} (h : G.Fine K r) : 0 < r := by
  linarith [h.one]

theorem span_pos : 0 < G.span := Nat.mul_pos G.hL G.hd
theorem s_pos : 0 < G.s := by linarith [G.hs]
theorem d_pos : 0 < (G.d : ℝ) := by exact_mod_cast G.hd
theorem gap_nonneg : 0 ≤ gap G.b := by unfold gap; linarith [slope_order G.hb]

theorem fee_bound {K r : ℝ} (h : G.Fine K r) (p : Mark) : -r ≤ G.fee (middle G.b) p := by
  have hm : middle G.b ∈ Set.Icc (slopePlus G.b) (slopeMinus G.b) := by
    unfold middle
    constructor <;> linarith [slope_order G.hb]
  have hrate := div_nonneg (speed_pos.le.trans (support_rate G.hb hm)) G.d_pos.le
  unfold fee
  have hb := p.bound
  by_cases hz : disp p.play = 0
  · have h₁ : (score p.play : ℝ) ≤ 1 := by exact_mod_cast (by omega : score p.play ≤ 1)
    rw [hz,Int.cast_zero,mul_zero]
    linarith [h.one]
  · have hle : |middle G.b * (disp p.play : ℝ)| ≤ r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) p.step).trans h.slope
    rw [show score p.play = 0 by omega,Nat.cast_zero]
    linarith [(abs_le.mp hle).1]

@[simp] theorem time_zero : G.time 0 = 0 := by simp [time]
theorem time_add (i j : ℕ) : G.time (i+j) = G.time i + G.time j := by
  simp [time,add_div]

theorem time_mul (n : ℕ) : G.time (n*G.d) = n := by
  rw [time,Nat.cast_mul,mul_div_cancel_right₀ _ G.d_pos.ne']

theorem time_mono : Monotone G.time :=
  fun _ _ hij => div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) G.d_pos.le

theorem shift_append (u v : List Mark) : G.shift (u++v) = G.shift u + G.shift v := by
  simp only [shift,net_append,Int.cast_add,List.length_append,time_add]
  ring

@[simp] theorem shift_nil : G.shift [] = 0 := by simp [shift]

theorem shift_single (p : Mark) : |G.shift [p]| ≤ 2 := by
  have h₁ : |G.b * G.time 1| ≤ 1 := by
    have ht : |G.time 1| ≤ 1 := by
      rw [time,abs_of_nonneg (div_nonneg (by simp) G.d_pos.le),div_le_iff₀ G.d_pos]
      simpa using (show 1 ≤ (G.d : ℝ) by exact_mod_cast G.hd)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans G.hb.le
  simp only [shift,net_cons,net_nil,add_zero,List.length_cons,List.length_nil]
  exact (abs_sub _ _).trans (by linarith [p.step])

theorem rel_add (a : ℕ) (x : ℤ) (w : List Mark) :
    G.rel (a+w.length) (x+net w) = G.rel a x + G.shift w := by
  simp only [rel,shift,Int.cast_add,time_add]
  ring

theorem defect (m : ℝ) (w : List Mark) :
    total (G.fee m) w = profile G.b * G.time w.length + m*G.shift w - gain w := by
  induction w with
  | nil => simp [total]
  | cons p w ih =>
    rw [show total (G.fee m) (p::w) = G.fee m p + total (G.fee m) w by simp [total],ih]
    simp only [fee,shift,time,List.length_cons,net_cons,gain_cons]
    push_cast
    ring

theorem defect_split (w : List Mark) :
    min (total (G.fee (slopePlus G.b)) w) (total (G.fee (slopeMinus G.b)) w) =
      total (G.fee (middle G.b)) w - gap G.b * |G.shift w| := by
  simp only [defect,gap,middle]
  rcases le_total 0 (G.shift w) with h|h
  · rw [min_eq_left (by linarith [mul_le_mul_of_nonneg_right (slope_order G.hb) h]),
      abs_of_nonneg h]
    ring
  · rw [min_eq_right (by linarith [mul_le_mul_of_nonpos_right (slope_order G.hb) h]),
      abs_of_nonpos h]
    ring

theorem tick_idx (a : ℕ) (x : ℤ) :
    G.tick (G.idx a x) ≤ a ∧ a < G.tick (G.idx a x) + G.span := by
  simp only [tick,base,idx,Int.toNat_natCast,Nat.mul_assoc]
  exact ⟨Nat.div_mul_le_self _ _,Nat.lt_div_mul_add G.span_pos⟩

theorem axis_idx (a : ℕ) (x : ℤ) :
    G.axis (G.idx a x) ≤ G.rel a x ∧ G.rel a x < G.axis (G.idx a x) + G.s := by
  simp only [axis,idx]
  refine ⟨(le_div_iff₀ G.s_pos).mp (Int.floor_le _),?_⟩
  simpa [add_mul] using (div_lt_iff₀ G.s_pos).mp (Int.lt_floor_add_one (G.rel a x / G.s))

theorem near (a : ℕ) (x : ℤ) (w : List Mark)
    (ht : w.length ≤ 2*G.span) (hs : |G.shift w| ≤ 2*G.s) :
    Near (G.idx a x) (G.idx (a+w.length) (x+net w)) := by
  constructor
  · have hu : (a+w.length) / G.span < a/G.span + 3 := by
      rw [Nat.div_lt_iff_lt_mul G.span_pos,add_mul]
      have := Nat.lt_div_mul_add (a := a) G.span_pos
      omega
    have hl := Nat.div_le_div_right (Nat.le_add_right a w.length) (c := G.span)
    simp only [idx,abs_le]
    omega
  · let z := G.idx a x
    let z' := G.idx (a+w.length) (x+net w)
    obtain ⟨hl,hu⟩ := G.axis_idx a x
    obtain ⟨hl',hu'⟩ := G.axis_idx (a+w.length) (x+net w)
    rw [rel_add] at hl' hu'
    obtain ⟨h₁,h₂⟩ := abs_le.mp hs
    have ha : |G.axis z' - G.axis z| ≤ 3*G.s := abs_le.mpr ⟨by unfold z z'; linarith,
      by unfold z z'; linarith⟩
    unfold axis at ha
    rw [← sub_mul,abs_mul,abs_of_pos G.s_pos] at ha
    have he := le_of_mul_le_mul_right ha G.s_pos
    change |z'.2-z.2| ≤ 3
    exact_mod_cast he

end Grid

theorem eta_pos {b : ℝ} (h : slopePlus b < slopeMinus b) : 0 < eta b := by
  unfold eta gap
  exact lt_min one_pos (by linarith)

theorem eventually_fine {b K : ℝ} (h : slopePlus b < slopeMinus b)
    (hK : 100*(1 + |slopeMinus b| + |slopePlus b|) ≤ K) :
    ∀ᶠ s : ℝ in atTop, 3 ≤ s ∧ ∀ G : Grid, G.b = b → G.s = s → G.Fine K (eta b*s) := by
  have ht : Tendsto (fun s : ℝ => eta b * s) atTop atTop :=
    tendsto_id.const_mul_atTop (eta_pos h)
  filter_upwards [eventually_ge_atTop (3 : ℝ),ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop |middle b|),
    ht.eventually (eventually_ge_atTop (4*(profile b - slopePlus b * b))),
    ht.eventually (eventually_ge_atTop (4*(profile b - slopeMinus b * b)))]
    with s hs h₁ hm hp hq
  refine ⟨hs,fun G hb he => ?_⟩
  have hn : 0 ≤ s := by linarith
  refine ⟨h₁,?_,?_,?_,?_,?_⟩ <;> rw [hb] <;> try rw [he]
  · exact hm
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hn
    have := min_le_right (1 : ℝ) (gap b / 4)
    unfold eta
    unfold gap at *
    linarith
  · rw [← mul_assoc,← add_mul]
    apply mul_le_mul_of_nonneg_right _ hn
    have hm' : |middle b| ≤ |slopePlus b| + |slopeMinus b| := by
      rw [middle,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [abs_add_le (slopePlus b) (slopeMinus b),abs_nonneg (slopePlus b),
        abs_nonneg (slopeMinus b)]
    unfold eta
    linarith [min_le_left (1 : ℝ) (gap b / 4),abs_nonneg (slopePlus b),abs_nonneg (slopeMinus b)]
  · exact hp
  · exact hq

end
end KPZ.Witness
