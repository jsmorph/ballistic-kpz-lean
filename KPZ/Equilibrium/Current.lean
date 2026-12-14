module

public import KPZ.Equilibrium.Stationarity

@[expose] public section

namespace KPZ.Equilibrium

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {π : ProbabilityMeasure Profile} {φ : ℕ → ℕ}

theorem Limit.integrable_slope (h : Limit π φ) (i : ℤ) :
    Integrable (fun y => (y i : ℝ)) (π : Measure Profile) :=
  (slope_moment_bound i (h.growth_upper 1 i).1 (h.growth_upper 1 (i-1)).1).1

theorem Limit.zero_slope (h : Limit π φ) (i : ℤ) :
    (∫ y, (y i : ℝ) ∂(π : Measure Profile)) = 0 := by
  have he := integral_preserving (h.reflect (2*i-1)) (continuous_coordinate i).measurable
  simp only [Equilibrium.reflect,show 2*i-1-i+1 = i by omega,Int.cast_neg,integral_neg] at he
  linarith

theorem centered_pin {μ : Measure Profile}
    (hi : ∀ j, Integrable (fun y => (y j : ℝ)) μ)
    (hz : ∀ j, (∫ y, (y j : ℝ) ∂μ) = 0) (i : ℤ) :
    Integrable (fun y => (pin y i : ℝ)) μ ∧ (∫ y, (pin y i : ℝ) ∂μ) = 0 := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hi := hi (n+1)
    simp only [pin_succ,Int.cast_add]
    exact ⟨ih.1.add hi,by rw [integral_add ih.1 hi,ih.2,hz,add_zero]⟩
  | pred n ih =>
    have he (y : Profile) : pin y (-n-1) = pin y (-n) - y (-n) := by
      have hp := pin_succ y (-n-1)
      rw [sub_add_cancel] at hp
      omega
    have hi := hi (-n)
    simp only [he,Int.cast_sub]
    exact ⟨ih.1.sub hi,by rw [integral_sub ih.1 hi,ih.2,hz,sub_zero]⟩

theorem Limit.centered_pin (h : Limit π φ) (i : ℤ) :
    Integrable (fun y => (pin y i : ℝ)) (π : Measure Profile) ∧
    (∫ y, (pin y i : ℝ) ∂(π : Measure Profile)) = 0 :=
  Equilibrium.centered_pin h.integrable_slope h.zero_slope i

theorem optimal_flat {ω : Slice} (hω : Regular ω) (i : ℤ) :
    ∃ j, ∀ f : Profile, f j + (height i ω : ℤ) ≤ flow f ω i := by
  obtain ⟨B,w,p,e⟩ := (hω.2 i).attained
  refine ⟨endpoint i w,fun f => ?_⟩
  obtain ⟨A,hA,hf⟩ := ((eventually_ge_atTop B).and (stabilizes hω i)).exists
  have hs := evolve_mono (hω.1.sublist hA) f i
  have hu := (p.le_height 1 f).trans hs
  rw [e,nsmul_one] at hu
  rw [← hf,height_reversal]
  simpa [reverse,Function.comp] using hu

def current (π : ProbabilityMeasure Profile) (i : ℤ) (t : ℝ≥0) :=
  ∫ p, rise i p.1 p.2 ∂(π : Measure Profile).prod (clocks t)

theorem Limit.mean_le_current (h : Limit π φ) (i : ℤ) (t : ℝ≥0) :
    mean t ≤ current π i t := by
  have hi := (h.growth_upper t i).1
  have hh : Integrable (fun ω => (height i ω : ℝ)) (clocks t) := by
    simpa using height_pow_integrable t i 1
  rw [← mean_height t i,current,integral_prod_symm _ hi]
  apply integral_mono_ae hh hi.integral_prod_right
  filter_upwards [regular_ae t,hi.prod_left_ae] with ω hω he
  obtain ⟨j,hj⟩ := optimal_flat hω i
  have h1 := h.centered_pin i
  have h2 := h.centered_pin j
  calc
    _ = ∫ y, (pin y j : ℝ) + (height i ω : ℝ) - pin y i ∂(π : Measure Profile) := by
      rw [integral_sub (f := fun y => (pin y j : ℝ) + height i ω)
        (h2.1.add (integrable_const _)) h1.1,integral_add h2.1 (integrable_const _),
        integral_const,probReal_univ,one_smul,h1.2,h2.2,zero_add,sub_zero]
    _ ≤ _ := by
      apply integral_mono ((h2.1.add (integrable_const _)).sub h1.1) he
      intro y
      change (pin y j : ℝ) + (height i ω : ℝ) - pin y i ≤ rise i y ω
      rw [rise,Int.cast_sub]
      exact sub_le_sub (by exact_mod_cast hj (pin y)) le_rfl

theorem Limit.current_add (h : Limit π φ) (i : ℤ) (s t : ℝ≥0) :
    current π i (s+t) = current π i s + current π i t := by
  let μ := (π : Measure Profile)
  let P := (μ.prod (clocks s)).prod (clocks t)
  let a : Profile × Slice × Slice → Profile × Slice := fun p => (p.1,join p.2)
  let b : (Profile × Slice) × Slice → Profile × Slice :=
    fun p => (advance p.1.1 p.1.2,p.2)
  have ha : MeasurePreserving a (μ.prod ((clocks s).prod (clocks t))) (μ.prod (clocks (s+t))) :=
    (MeasurePreserving.id μ).prod (join_clocks s t)
  have hab := ha.comp (measurePreserving_prodAssoc μ (clocks s) (clocks t))
  have hb : MeasurePreserving b P (μ.prod (clocks t)) := (h.stationary s).prod (MeasurePreserving.id _)
  have h1 : Integrable (fun p => rise i p.1.1 p.1.2) P :=
    (h.growth_upper s i).1.comp_fst _
  have h2 : Integrable (fun p => rise i (advance p.1.1 p.1.2) p.2) P :=
    hb.integrable_comp_of_integrable (h.growth_upper t i).1
  calc
    _ = ∫ p, rise i p.1.1 (join (p.1.2,p.2)) ∂P :=
      (integral_preserving hab (measurable_rise i)).symm
    _ = ∫ p, rise i p.1.1 p.1.2 + rise i (advance p.1.1 p.1.2) p.2 ∂P := by
      apply integral_congr_ae
      have hr : ∀ᵐ p ∂μ.prod ((clocks s).prod (clocks t)),
          Regular p.2.1 ∧ Regular p.2.2 ∧ Regular (join p.2) :=
        Measure.quasiMeasurePreserving_snd.ae (regular_pair s t)
      filter_upwards [(measurePreserving_prodAssoc μ (clocks s) (clocks t)).quasiMeasurePreserving.ae hr]
        with p hh
      exact rise_join hh.1 hh.2.1 hh.2.2 i p.1.1
    _ = _ := by
      rw [integral_add h1 h2]
      exact congrArg₂ (· + ·) (integral_preserving measurePreserving_fst (measurable_rise i))
        (integral_preserving hb (measurable_rise i))

theorem Limit.current_multiple (h : Limit π φ) (i : ℤ) (t : ℝ≥0) (n : ℕ) :
    current π i (n*t) = n * current π i t := by
  induction n with
  | zero =>
    have hz := h.current_add i 0 0
    rw [zero_add] at hz
    rw [Nat.cast_zero,zero_mul,Nat.cast_zero,zero_mul]
    linarith
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,h.current_add,ih,Nat.cast_succ,add_mul,one_mul]

theorem Limit.current_eq (h : Limit π φ) (i : ℤ) (t : ℝ≥0) :
    current π i t = speed * t := by
  refine le_antisymm (h.growth_upper t i).2 ?_
  rcases eq_or_ne t 0 with ht|ht
  · subst t
    rw [NNReal.coe_zero,mul_zero]
    exact (mean_nonneg 0).trans (h.mean_le_current i 0)
  have hp := pos_of_ne_zero ht
  have hm : Tendsto (fun n : ℕ => (n : ℝ≥0)*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp
  apply le_of_tendsto ((mean_speed.comp hm).mul_const (t : ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,NNReal.coe_mul,NNReal.coe_natCast]
  have h' := NNReal.coe_pos.mpr hp
  rw [← div_div,div_mul_cancel₀ _ h'.ne',div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm (current π i t)]
  exact (h.mean_le_current i (n*t)).trans_eq (h.current_multiple i t n)

end
end KPZ.Equilibrium
