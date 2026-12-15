module

public import KPZ.Centered.Change

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Barrier PressureBlocks Real

variable {n i j : ℕ} {s t : ℝ≥0} {y : ℤ} {C D E v H R M r : ℝ}

theorem slab_measure (s : ℝ≥0) (hij : i ≤ j) (hj : j ≤ n) :
    MeasurePreserving (slab i j) (grid s n) (clocks (((j-i:ℕ):ℝ≥0)*s)) :=
  (collapse_grid s (j-i)).comp (part_grid s (show i+(j-i) ≤ n by omega))

theorem first_measure (s : ℝ≥0) (hj : j ≤ n) :
    MeasurePreserving (slab 0 j) (grid s n) (clocks (j*s)) := by
  simpa only [Nat.sub_zero] using slab_measure s (Nat.zero_le j) hj

private theorem prefix_depth (s : ℝ≥0) (n : ℕ) :
    ∀ᵐ ω ∂grid s n, ∀ i ≤ n, FiniteDepth (slab 0 i ω) 0 := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
  filter_upwards [(first_measure s hi).quasiMeasurePreserving.ae (finite_depth (i*s))]
    with ω h using h 0

private theorem slab_depth (s : ℝ≥0) (n : ℕ) :
    ∀ᵐ ω ∂grid s n, ∀ i x, FiniteDepth (ω i) x :=
  ae_all_iff.mpr fun i => (grid_eval s i).quasiMeasurePreserving.ae (finite_depth s)

def Failure (s : ℝ≥0) (P : Sample n → Prop) (b : ℝ) :=
  (grid s n).real {ω | ¬ P ω} ≤ b

theorem Failure.and {a b : ℝ} {P Q : Sample n → Prop} (hP : Failure s P a)
    (hQ : Failure s Q b) : Failure s (fun ω => P ω ∧ Q ω) (a+b) := by
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add hP hQ))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω h
  exact not_and_or.mp h

theorem Failure.all {b : ℝ} {P : Sample n → Fin n → Prop}
    (h : ∀ i, Failure s (fun ω => P ω i) b) :
    Failure s (fun ω => ∀ i, P ω i) (n*b) := by
  let f : Fin n → Set (Sample n) := fun i => {ω | ¬ P ω i}
  refine le_trans ?_ ((measureReal_iUnion_fintype_le (μ := grid s n) f).trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    exact Set.mem_iUnion.mpr (not_forall.mp hω)
  · apply le_trans (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => b) (fun i _ => h i))
    simp

theorem Layout.whole (h : Layout n s t y C D v H R) :
    MeasurePreserving (slab 0 n) (grid s n) (clocks t) :=
  h.partition.symm ▸ first_measure s (le_refl n)

theorem Layout.reach (h : Layout n s t y C D v H R) (hv : v ≤ reachRate (1/2)*t) :
    Failure s (fun ω : Sample n => passageScore 0 y (slab 0 n ω) ≠ ⊥) (exp (-v)) := by
  have hl := inaccessible_le (h.pos.trans_le h.le) (by norm_num : (1:ℝ)/2 < 1) (i := 0)
    (j := y) (by rw [Int.cast_zero,sub_zero];linarith [h.cone])
  unfold Failure
  simp only [ne_eq,not_not]
  refine (h.whole.measureReal_preimage (measurable_unreachable 0 y).nullMeasurableSet).le.trans
    (hl.trans (exp_le_exp.mpr ?_))
  linarith

theorem Layout.bound (h : Layout n s t y C D v H R)
    (hu : (clocks t).real {ξ | H < |Q0 t 0 y ξ|} ≤ 5*exp (-v)) :
    Failure s (fun ω : Sample n => Q0 t 0 y (slab 0 n ω) ≤ H) (5*exp (-v)) := by
  apply le_trans _ ((h.whole.measureReal_preimage
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_Q0 t 0 y))).nullMeasurableSet).le.trans hu)
  exact measureReal_mono (fun ω hω => (lt_of_not_ge hω).trans_le (le_abs_self _))
    (measure_ne_top _ _)


def LowerBound (s : ℝ≥0) (C v : ℝ) : Prop :=
  ∀ t : ℝ≥0, s ≤ t → ∀ D : ℝ, 1 ≤ D →
    (clocks t).real {ξ | ¬ Lower t D C v ξ} ≤ 14*D*exp (-v)

theorem Layout.starts (h : Layout n s t y C D v H R) (hl : LowerBound s C v) (i : Fin n) :
    Failure s (fun ω : Sample n => 0 < i.val → Lower (i.val*s) 1 C v (slab 0 i ω))
      (14*exp (-v)) := by
  rcases Nat.eq_zero_or_pos i.val with hi|hi
  · have hz : {ω : Sample n | ¬(0 < i.val → Lower (i.val*s) 1 C v (slab 0 i ω))} = ∅ := by
      ext; simp [hi]
    unfold Failure
    rw [hz,measureReal_empty]
    positivity
  · have hs : s ≤ i.val*s := le_mul_of_one_le_left h.pos.le (by exact_mod_cast hi)
    have hh := hl _ hs 1 le_rfl
    rw [mul_one] at hh
    refine le_trans ?_ (((first_measure s i.isLt.le).measureReal_preimage
      (measurable_lower _ _ _ _).compl.nullMeasurableSet).le.trans hh)
    exact measureReal_mono (fun ω hω hh => hω (fun _ => hh)) (measure_ne_top _ _)

theorem Layout.ends (h : Layout n s t y C D v H R) (i : Fin n) :
    Failure s (fun ω : Sample n =>
      slab i n ω ∉ offers (((n-i.val:ℕ):ℝ≥0)*s) Set.univ {y} (-(2*v*beta t)))
      (3*exp (-v)) := by
  let a := ((n-i.val:ℕ):ℝ≥0)*s
  have ha : 0 < a := mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt)) h.pos
  have hb : a ≤ t := by
    rw [h.partition]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) h.pos.le
  have he := offers_finish (u := 2*v*beta t) (h.pos.trans_le h.le) ha
    (show (a:ℝ) ≤ 1*t by rw [one_mul];exact NNReal.coe_le_coe.mpr hb) Set.univ y
  rw [mul_div_cancel_right₀ _ (beta_pos t).ne'] at he
  have he' := he.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show 1-2*v ≤ -v by linarith [h.tail])) (by norm_num))
  unfold Failure
  simp only [not_not]
  exact ((slab_measure s i.isLt.le le_rfl).measureReal_preimage
    (offers_measurable _ _ _ _).nullMeasurableSet).le.trans he'

theorem Layout.good {K : ℝ} (h : Layout n s t y C D v H R) (hl : LowerBound s C v)
    (hr : 1 ≤ r) (hv : v ≤ reachRate (1/2)*t)
    (hu : (clocks t).real {ξ | H < |Q0 t 0 y ξ|} ≤ 5*exp (-v))
    (hp : (clocks s).real {ξ | ¬ EveryPair s D E ξ} ≤ K*D^r*exp (-v)) :
    Failure s (Good n s t y C D E v H) (n*(37+K)*D^r*exp (-v)) := by
  have hf (i : Fin n) : Failure s (fun ω : Sample n => Lower s D C v (ω i))
      (14*D*exp (-v)) := ((grid_eval s i).measureReal_preimage
    (measurable_lower _ _ _ _).compl.nullMeasurableSet).le.trans (hl s le_rfl D h.radius)
  have hk (i : Fin n) : Failure s (fun ω : Sample n => EveryPair s D E (ω i))
      (K*D^r*exp (-v)) := ((grid_eval s i).measureReal_preimage
    (measurable_everyPair _ _ _).compl.nullMeasurableSet).le.trans hp
  have h₀ := ((h.reach hv).and (h.bound hu)).and
    (Failure.all fun i => (((h.starts hl i).and (h.ends i)).and (hf i)).and (hk i))
  refine le_trans ?_ (le_trans h₀ ?_)
  · apply real_mono_ae
    filter_upwards [coherent_ae s n,prefix_depth s n,slab_depth s n] with ω hc hd he hω hh
    exact hω ⟨hc,hd,he,hh.1.1,hh.1.2,fun i => (hh.2 i).1.1.1,fun i => (hh.2 i).1.1.2,
      fun i => (hh.2 i).1.2,fun i => (hh.2 i).2⟩
  · have hd : D ≤ D^r := self_le_rpow_of_one_le h.radius hr
    have hn : (1:ℝ) ≤ n := by exact_mod_cast h.size
    have he := exp_pos (-v)
    have h₁ := mul_le_mul_of_nonneg_right hn he.le
    have h₂ := mul_le_mul_of_nonneg_right (h.radius.trans hd)
      (mul_nonneg (Nat.cast_nonneg n) he.le)
    have h₃ := mul_le_mul_of_nonneg_right hd (mul_nonneg (Nat.cast_nonneg n) he.le)
    linarith only [h₁,h₂,h₃]

end
end KPZ.Centered
