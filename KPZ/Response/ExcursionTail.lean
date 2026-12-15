module

public import KPZ.Response.Excursion
public import KPZ.Response.ExcursionScale

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

variable {t T : ℝ≥0} {u c : ℝ}

theorem excursion_recursion {a d : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hs : (a+d)*beta t ≤ u*beta (t+t)) (R : ℕ) :
    (clocks (t+t)).real {ω | ¬ExcursionBound (t+t) c u R ω} ≤
      2 * ((clocks t).real {ω | ¬ExcursionBound t c a R ω} +
        (clocks t).real {ω | ¬GoodWindow t c d R ω}) := by
  let E := {ω | ¬ExcursionBound t c a R ω}
  let F := {ω | ¬GoodWindow t c d R ω}
  have hm : MeasurableSet (E ∪ F) := (excursionBound_measurable _ _ _ _).compl.union
    (goodWindow_measurable _ _ _ _).compl
  have hf : MeasurePreserving Prod.fst ((clocks t).prod (clocks t)) (clocks t) :=
    measurePreserving_fst
  have hg : MeasurePreserving Prod.snd ((clocks t).prod (clocks t)) (clocks t) :=
    measurePreserving_snd
  have hi : KPZ.join ⁻¹' {ω | ¬ExcursionBound (t+t) c u R ω}
      ≤ᵐ[(clocks t).prod (clocks t)] Prod.fst ⁻¹' (E ∪ F) ∪ Prod.snd ⁻¹' (E ∪ F) := by
    filter_upwards [hf.quasiMeasurePreserving.ae (finite_depth t),
      hg.quasiMeasurePreserving.ae (finite_depth t)] with p h₁ h₂
    simp only [Set.mem_preimage,Set.mem_union,E,F,Set.mem_ofPred_eq]
    exact fun hn => by_contra fun ha => by
      push Not at ha
      exact hn (ExcursionBound.join ht hc hs h₁ h₂ ha.1.2 ha.2.2 ha.1.1 ha.2.1)
  rw [← (join_clocks t t).measureReal_preimage (s := {ω | ¬ExcursionBound (t+t) c u R ω})
    (excursionBound_measurable (t+t) c u R).compl.nullMeasurableSet]
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hi)).trans
  apply (measureReal_union_le _ _).trans
  rw [hf.measureReal_preimage hm.nullMeasurableSet,hg.measureReal_preimage hm.nullMeasurableSet,
    two_mul]
  exact add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)

private theorem base_card (hT : 1 ≤ T) (ht : 0 < t) (h : t ≤ 2*T) (R : ℕ) :
    ((window 0 R).card : ℝ) ≤ 4*T * (1 + R/spatialWidth t) := by
  have hw := spatialWidth_pos ht
  have hp : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hh : spatialWidth t ≤ 2*T := (spatialWidth_le t).trans (by exact_mod_cast h)
  have hs := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ R/spatialWidth t)
  rw [mul_div_cancel₀ _ hw.ne'] at hs
  rw [window_card]
  push_cast
  linarith

private theorem excursion_base (ht : 1 ≤ t) (hT : 1 ≤ T) (hh : t ≤ 2*T)
    (hc : 0 < c) (hc' : 9*c ≤ 1) (hu : 0 < u) (R m : ℕ) :
    (clocks t).real {ω | ¬ExcursionBound t c u R ω} ≤
      (4*T*exp (18*T)*m.factorial) * (1+R/spatialWidth t) / u^m := by
  have ht₀ := zero_lt_one.trans_le ht
  have hw := spatialWidth_pos ht₀
  have hs : {ω | ¬ExcursionBound t c u R ω} ⊆
      ⋃ x ∈ window 0 R, {ω | ∃ B w, Path (ω B) x w ∧ u < (w.length:ℝ)} := by
    intro ω hω
    by_contra hn
    apply hω
    exact ExcursionBound.of_length ht hc.le hc' hu.le fun x hx B w hp =>
      le_of_not_gt fun h => hn (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,B,w,hp,h⟩⟩)
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum (fun x _ => path_length_tail t x u)).trans
  rw [Finset.sum_const,nsmul_eq_mul,exp_sub]
  have h₁ : exp (9*t) ≤ exp (18*T) := exp_le_exp.mpr
    (by linarith [show (t:ℝ) ≤ 2*T by exact_mod_cast hh])
  have h₂ : 1/exp u ≤ (m.factorial:ℝ) / u^m := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp u hu.le m)
  rw [div_eq_mul_one_div]
  exact (mul_le_mul (base_card hT ht₀ hh R)
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq
      (by ring)

private theorem error_sum {m : ℕ} {r s C A a δ : ℝ}
    (hm : 8 ≤ (1+δ)^m) (hu : 0 < u) (ha : 0 < a) (hd : 0 < δ)
    (hC : 0 < C) (h : 24*A/(δ*a)^m ≤ C) (hr : 0 ≤ r) (hs : r ≤ 2*s) :
    2 * (C*r / ((1+δ)*u)^m + 3*r*(A/(δ*a*u)^m)) ≤ C*s/u^m := by
  have h₂ : C*r / ((1+δ)*u)^m ≤ C*r / (8*u^m) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  have h₃ : 3*r*(A/(δ*a*u)^m) ≤ C*r / (8*u^m) := by
    rw [mul_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r*u^m)]
  apply (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← add_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C*u^m)]

private theorem width_ratio_le (ht : 0 < t) (R : ℕ) :
    1 + R/spatialWidth t ≤ 2 * (1 + R/spatialWidth (t+t)) := by
  have hw := spatialWidth_pos ht
  have hu := spatialWidth_pos (show 0 < t+t by positivity)
  have hp := NNReal.coe_pos.mpr ht
  have hh := (spatialWidth_ratio ht (le_add_of_nonneg_right ht.le)).1
  rw [NNReal.coe_add,div_le_div_iff₀ (by positivity) hu] at hh
  have he : spatialWidth (t+t) ≤ 2*spatialWidth t :=
    le_of_mul_le_mul_left (by linarith : (t:ℝ)*_ ≤ (t:ℝ)*(2*spatialWidth t)) hp
  have hs : (R:ℝ)/spatialWidth t ≤ 2 * (R/spatialWidth (t+t)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hw hu]
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) R)]
  linarith

theorem excursion_tail {m : ℕ} {A a δ : ℝ} {f : ℝ≥0 → ℝ}
    (hm : 8 ≤ (1+δ)^m) (hT : 1 ≤ T) (ha : 0 < a) (hd : 0 < δ)
    (hc : 0 < c) (hc' : 9*c ≤ 1) (hA : 0 < A)
    (hb : ∀ t : ℝ≥0, 1 ≤ t → a ≤ f t ∧ f t ≤ 1 ∧
      (1+2*δ)*(f t * beta t) ≤ f (t+t) * beta (t+t))
    (hk : ∀ t : ℝ≥0, T ≤ t → ∀ u : ℝ, 0 < u → ∀ j : ℤ,
      (clocks t).real {ω | ¬GoodCell t c u j ω} ≤ A/u^m) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, T ≤ t → ∀ R : ℕ, ∀ u : ℝ, 0 < u →
      (clocks t).real {ω | ¬ExcursionBound t c u R ω} ≤
        C*(1+R/spatialWidth t)/u^m := by
  let B := 4*T*exp (18*T)*m.factorial
  let C := B/a^m + 24*A/(δ*a)^m
  have hB : 0 < B := by
    have := zero_lt_one.trans_le hT
    unfold B
    positivity
  have hC : 0 < C := by unfold C; positivity
  have hC₁ : B/a^m ≤ C := le_add_of_nonneg_right (by positivity)
  have hC₂ : 24*A/(δ*a)^m ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C,hC,?_⟩
  intro t ht R u hu
  have hh : f t * u ≤ u := mul_le_of_le_one_left hu.le (hb t (hT.trans ht)).2.1
  apply le_trans (measureReal_mono (show {ω | ¬ExcursionBound t c u R ω} ⊆
    {ω | ¬ExcursionBound t c (f t*u) R ω} from fun _ hn he => hn (he.mono hh)))
  clear hh
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ≥0) < 2)
  induction n generalizing t u with
  | zero =>
    rw [pow_zero] at hn
    exact (hn.not_ge (hT.trans ht)).elim
  | succ n ih =>
    have ht₁ := hT.trans ht
    have hw := spatialWidth_pos (zero_lt_one.trans_le ht₁)
    have hft := (hb t ht₁).1
    have hft' := ha.trans_le hft
    rcases le_or_gt t (2*T) with hh|hh
    · apply (excursion_base ht₁ hT hh hc hc' (mul_pos hft' hu) R m).trans
      rw [mul_pow,← div_div,← div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left hB.le
        (by positivity) (pow_le_pow_left₀ ha.le hft m)).trans hC₁) (by positivity)
    let s := t/2
    have hs : T ≤ s := (le_div_iff₀ (by norm_num)).mpr (by rw [mul_comm]; exact hh.le)
    have hs₀ := zero_lt_one.trans_le (hT.trans hs)
    have hn' : s < 2^n := (div_lt_iff₀ (by norm_num)).mpr (by rwa [← pow_succ])
    have hi := ih s hs _ (by positivity : 0 < (1+δ)*u) hn'
    have he := goodWindow_failure hs₀ (by positivity : 0 ≤ A/(δ*a*u)^m)
      (hk s hs _ (by positivity)) R
    have hq := spatialWidth_pos hs₀
    have hfs := hb s (hT.trans hs)
    have hr : (f s*((1+δ)*u) + δ*a*u)*beta s ≤ f (s+s)*u*beta (s+s) := by
      linarith only [mul_le_mul_of_nonneg_right hfs.2.2 hu.le,
        mul_le_mul_of_nonneg_right hfs.1 (show 0 ≤ δ*u*beta s from
          mul_nonneg (mul_pos hd hu).le (beta_pos _).le)]
    rw [show t = s+s from (add_halves t).symm]
    apply (excursion_recursion hs₀ hc hr R).trans
    exact (mul_le_mul_of_nonneg_left (add_le_add hi he) (by norm_num)).trans
      (error_sum hm hu ha hd hC hC₂ (by positivity) (width_ratio_le hs₀ R))

end Response

end
end KPZ
