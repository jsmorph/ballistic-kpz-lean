module

public import KPZ.Comparison.Shape.Master

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}

structure Slab (S : Set ℝ) (n : ℝ≥0) (a d : ℝ) : Prop where
  start : a ∈ S
  finish : d ∈ S
  left : -(n:ℝ) ≤ a
  time : a < d
  right : d ≤ n

theorem Slab.mono (hs : Slab S n a d) {V : Set ℝ} (h : S ⊆ V) :
    Slab V n a d := ⟨h hs.start,h hs.finish,hs.left,hs.time,hs.right⟩

theorem Slab.sub (hs : Slab S n a d) (he : e ∈ S) (hf : f ∈ S) (ha : a ≤ e)
    (h : e < f) (hd : f ≤ d) : Slab S n e f :=
  ⟨he,hf,hs.left.trans ha,h,hd.trans hs.right⟩

theorem Slab.first (hs : Slab S n a d) (he : e ∈ S) (ha : a < e) (hd : e ≤ d) :
    Slab S n a e := hs.sub hs.start he le_rfl ha hd

theorem Slab.last (hs : Slab S n a d) (he : e ∈ S) (ha : a ≤ e) (hd : e < d) :
    Slab S n e d := hs.sub he hs.finish ha hd le_rfl

theorem Slab.duration_pos (hs : Slab S n a d) : 0 < duration a d := span_pos hs.time

theorem Slab.bound (hs : Slab S n a d) (hn : 1 ≤ n) :
    spanScale a d ≤ 2*n := by
  have h := (spanScale_bounds hn hs.left hs.right hs.time).2
  rw [← NNReal.coe_le_coe]
  simpa using h

def bracket (n t : ℝ≥0) (r : ℝ) := r+log (2+(n:ℝ)/t)

theorem bracket_ge (n t : ℝ≥0) (r : ℝ) : r ≤ bracket n t r :=
  le_add_of_nonneg_right (log_two_add (by positivity))

theorem bracket_mono (ht : 0 < t) (h : t ≤ T) (n : ℝ≥0) (r : ℝ) :
    bracket n T r ≤ bracket n t r :=
  add_le_add_right (Real.log_le_log (by positivity : 0 < 2+(n:ℝ)/T)
    (add_le_add_right (div_le_div_of_nonneg_left n.coe_nonneg (NNReal.coe_pos.mpr ht)
      (show (t:ℝ) ≤ T from h)) _)) _

def Near (n : ℝ≥0) (R : ℝ) (i : ℤ) := |(i:ℝ)| ≤ R*spatialWidth n

theorem Near.mono (h : Near n R i) (hn : 0 < n) (hR : R ≤ B) : Near n B i :=
  le_trans h (mul_le_mul_of_nonneg_right hR (spatialWidth_pos hn).le)

theorem Near.diff (h : Near n R i) (h' : Near n B j) : |(j:ℝ)-i| ≤ (B+R)*spatialWidth n := by
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add h' h)

theorem Near.log_le (h : Near n (D*r^P) i) (hn : 0 < n) (hD : 0 ≤ D)
    (hP : 0 ≤ P) (hr : 1 ≤ r) :
    log (2+|(i:ℝ)|/spatialWidth n) ≤ (2+D+P)*r := by
  have hw := spatialWidth_pos hn
  have hr' := zero_lt_one.trans_le hr
  have h₀ := (div_le_iff₀ hw).mpr h
  have h₁ : 2+|(i:ℝ)|/spatialWidth n ≤ (2+D)*r^P := by
    linarith only [h₀,one_le_rpow hr hP]
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow hr'] at h₂
  linarith only [h₂,log_le_sub_one_of_pos (by positivity : 0 < 2+D),
    le_mul_of_one_le_right (by positivity : 0 ≤ 2+D) hr,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hr') hP,hP]

theorem Near.weight_le (h : Near n (D*r^P) i) (hn : 0 < n) (hD : 0 ≤ D)
    (hP : 0 ≤ P) (hr : 1 ≤ r) (t : ℝ≥0) :
    Shape.weight n t i r ≤ (3+D+P)*bracket n t r := by
  change bracket n t r + _ ≤ _
  linarith only [h.log_le hn hD hP hr,mul_le_mul_of_nonneg_left (bracket_ge n t r)
    (by positivity : 0 ≤ 2+D+P)]

end
end KPZ.Comparison.Motion
