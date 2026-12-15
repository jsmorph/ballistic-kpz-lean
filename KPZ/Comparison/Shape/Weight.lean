module

public import KPZ.Comparison.Shape.Aggregate

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {N l m : ℕ} {n : ℝ≥0} {a d e u : ℝ}

def weight (n t : ℝ≥0) (x r : ℝ) :=
  r+log (2+(n:ℝ)/t)+log (2+|x|/spatialWidth n)

theorem log_two_add {x : ℝ} (hx : 0 ≤ x) : 0 ≤ log (2+x) :=
  log_nonneg (by linarith)

theorem weight_ge (hn : 0 < n) (t : ℝ≥0) (x r : ℝ) : r ≤ weight n t x r := by
  have hw := spatialWidth_pos hn
  unfold weight
  linarith only [log_two_add (by positivity : 0 ≤ (n:ℝ)/t),
    log_two_add (by positivity : 0 ≤ |x|/spatialWidth n)]

theorem weight_mono (hn : 0 < n) (ht : 0 < t) (h : t ≤ T) (x r : ℝ) :
    weight n T x r ≤ weight n t x r := by
  have hn' : 0 < (n:ℝ) := hn
  have ht' : 0 < (t:ℝ) := ht
  have h' : (t:ℝ) ≤ T := h
  apply add_le_add_left
  apply add_le_add_right
  exact Real.log_le_log (by positivity) (add_le_add_right
    (div_le_div_of_nonneg_left hn'.le ht' h') _)

theorem weight_transfer (hn : 0 < n) (ht : 0 < t) (h : (T:ℝ) ≤ M*t)
    (hT : 0 < T) (hM : 1 ≤ M) (x r : ℝ) :
    weight n t x r ≤ weight n T x r + log M := by
  have ht' : 0 < (t:ℝ) := ht
  have hn' : 0 < (n:ℝ) := hn
  have hT' : 0 < (T:ℝ) := hT
  have hm := zero_lt_one.trans_le hM
  have h' : (n:ℝ)/t ≤ (n:ℝ)/T*M := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ ht' hT',mul_assoc]
    exact mul_le_mul_of_nonneg_left h hn'.le
  have hl := Real.log_le_log (by positivity : 0 < 2+(n:ℝ)/t)
    (show 2+(n:ℝ)/t ≤ (2+(n:ℝ)/T)*M by linarith)
  rw [Real.log_mul (by positivity) hm.ne'] at hl
  unfold weight
  linarith

theorem tick_mul (m l : ℕ) : tick (m+l) = tick m*tick l := pow_add _ _ _

theorem tick_mono : StrictMono tick := pow_right_strictMono₀ (by norm_num : (1:ℝ≥0) < 2)

theorem tick_near (hn : 1 ≤ n) : ∃ l, tick l ≤ n ∧ n < tick (l+1) :=
  exists_nat_pow_near hn (by norm_num)

theorem tick_gap (hN : tick N ≤ n) (hn : n < tick (N+1)) (hl : tick l ≤ n) :
    |(((N:ℤ)-l:ℤ):ℝ)| ≤ (n:ℝ)/tick l := by
  have hk := Nat.le_of_lt_succ (tick_mono.lt_iff_lt.mp (hl.trans_lt hn))
  have hd : (N:ℤ)-l = (N-l:ℕ) := by omega
  have hp : 0 < (tick l:ℝ) := tick_pos _
  rw [hd, Int.cast_natCast,abs_of_nonneg (by positivity),le_div_iff₀ hp]
  calc
    _ ≤ (tick (N-l):ℝ)*tick l := by
      gcongr
      rw [tick_real]
      exact_mod_cast (Nat.lt_two_pow_self (n := N-l)).le
    _ = (tick N:ℝ) := by rw [← NNReal.coe_mul,← tick_mul,Nat.sub_add_cancel hk]
    _ ≤ n := hN

theorem cell_gap (ht : 0 < t) (hs : t ≤ T) (hn : t ≤ n) (x : ℝ) :
    |x|/spatialWidth T ≤ |x|/spatialWidth n*((n:ℝ)/t) := by
  have hn' := ht.trans_le hn
  have ht' : 0 < (t:ℝ) := ht
  have hn'' : 0 < (n:ℝ) := hn'
  have hw := spatialWidth_pos ht
  have hw' := spatialWidth_pos hn'
  refine (div_le_div_of_nonneg_left (abs_nonneg _) hw (spatialWidth_mono ht hs)).trans ?_
  have h := (div_le_div_iff₀ hn'' hw').mp (spatialWidth_ratio ht hn).1
  rw [div_mul_div_comm,div_le_div_iff₀ hw (by positivity),mul_assoc,mul_comm (spatialWidth n),mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem level_ge (r : ℝ) (N l : ℕ) (j k i : ℤ) : r ≤ level r N l j k i :=
  (((cellParameter_ge _ _).trans (cellParameter_ge _ _)).trans
    (cellParameter_ge _ _)).trans (cellParameter_ge _ _)

theorem level_le {x' : ℤ} (hN : tick N ≤ n) (hn : n < tick (N+1)) (hl : tick l ≤ n)
    (hj : |atGrid l j| ≤ 2*n) (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ M)
    (hi : x' ∈ cell (cellSize (gridWidth l k)) i) (hr : 1 ≤ r) :
    level r N l j k i ≤ (16+2*M)*weight n (tick l) x' r := by
  have ht : 0 < (tick l:ℝ) := tick_pos _
  have hnn := (tick_pos _).trans_le hl
  have hw := spatialWidth_pos hnn
  have hs := (tick_pos l).trans_le (width_le hk _)
  have hn' : 0 < (n:ℝ) := hnn
  have hk₀ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hM := hk₀.trans hk'
  let a := (n:ℝ)/tick l
  let b := |(x':ℝ)|/spatialWidth n
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hh : 0 ≤ log (2+a) := log_two_add ha
  have hf : 0 ≤ log (2+b) := log_two_add hb
  have h₁ : log (1+|(((N:ℤ)-l:ℤ):ℝ)|) ≤ log (2+a) :=
    Real.log_le_log (by positivity) (add_le_add (by norm_num) (tick_gap hN hn hl))
  have hv : |(j:ℝ)| ≤ 2*a := by
    unfold atGrid at hj
    rw [abs_mul,abs_of_pos ht] at hj
    rwa [show 2*a = 2*n/(tick l:ℝ) by unfold a; ring, le_div_iff₀ ht]
  have h₂ := Real.log_le_log (by positivity : 0 < 1+|(j:ℝ)|)
    (show 1+|(j:ℝ)| ≤ 2*(2+a) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at h₂
  have h₃ : log (1+|(k:ℝ)|) ≤ M :=
    (log_le_sub_one_of_pos (by positivity)).trans (by rw [abs_of_pos (by linarith)]; linarith)
  have h₄ : |(i:ℝ)| ≤ 1+b*a :=
    (cell_index_bound (cellSize_pos hs) hi (spatialWidth_pos hs) (Nat.le_ceil _)).trans
      (add_le_add_right (cell_gap (tick_pos _) (width_le hk _) hl _) _)
  have h₅ := Real.log_le_log (by positivity : 0 < 1+|(i:ℝ)|)
    (show 1+|(i:ℝ)| ≤ (2+b)*(2+a) by linarith)
  rw [Real.log_mul (by positivity) (by positivity)] at h₅
  unfold level cellParameter weight
  change _ ≤ (16+2*M)*(r+log (2+a)+log (2+b))
  have h₆ := mul_le_mul_of_nonneg_left (show 1 ≤ r+log (2+a)+log (2+b) by linarith)
    (show 0 ≤ M by linarith)
  linarith only [h₁,h₂,h₃,h₅,h₆,hh,hf,hr,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end
end KPZ.Comparison.Shape
