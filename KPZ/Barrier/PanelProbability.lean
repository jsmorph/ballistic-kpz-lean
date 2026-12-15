module

public import KPZ.Barrier.Confinement

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Calibration Real

theorem decision_bound_prob (t : ℝ≥0) (m : ℕ) (x : ℤ) :
    (clocks t).real {ξ | ¬Decision (10*((t:ℝ)+m)) x ξ} ≤ exp (-(m:ℝ)) := by
  let k := ⌈10*((t:ℝ)+m)⌉₊
  apply le_trans _ ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((word_bound t x k).trans (min_le_right _ _))).trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ξ hn
    unfold Decision at hn
    push Not at hn
    obtain ⟨B,hB⟩ := hn
    obtain ⟨p,hp,he⟩ := depth_attained (ξ B) x
    exact ⟨B,p,hp,Nat.ceil_le.mpr (he ▸ hB.le)⟩
  rw [ENNReal.toReal_ofReal (exp_pos _).le,exp_le_exp]
  have hh : 10*((t:ℝ)+m) ≤ k := Nat.le_ceil _
  linarith only [hh,mul_le_mul_of_nonneg_right exp_one_lt_three.le t.coe_nonneg,
    Nat.cast_nonneg (α := ℝ) m,t.coe_nonneg]

theorem panel_of_shift {t : ℝ≥0} {m : ℕ} {x : ℤ} {ξ : Slice} {E c : ℝ}
    (ht : 0 < (t:ℝ)) (hd : Decision (10*((t:ℝ)+m)) x ξ)
    (h₁ : ConeAccurate t maxSpeed 0.99 E (relabel (Equiv.addRight x) ξ))
    (h₂ : FarLower t c (relabel (Equiv.addRight x) ξ)) :
    Panel m E (min c 1) t x ξ := by
  have hx : |((0:ℤ):ℝ)| ≤ maxSpeed*t := by
    rw [Int.cast_zero,abs_zero]
    exact mul_nonneg maxSpeed_pos.le t.coe_nonneg
  refine ⟨hd,?_,?_⟩
  · intro _ y hy
    have hk : |(((y-x:ℤ):ℝ)-(0:ℤ))/t| ≤ 0.99 := by
      rw [abs_div,Int.cast_zero,sub_zero,Int.cast_sub,abs_of_pos ht,div_le_iff₀ ht]
      unfold dist at hy
      linarith
    have h := h₁ 0 (y-x) hx hk
    simpa only [AccuratePair,score_shift,zero_add,sub_add_cancel,shapeCost,Int.cast_zero,
      Int.cast_sub,sub_zero] using h
  intro _ y hy
  have hk : (t:ℝ)/4 < |((y-x:ℤ):ℝ)-(0:ℤ)| := by
    simpa only [Int.cast_zero,Int.cast_sub,sub_zero,dist] using hy
  have hh := (h₂ 0 (y-x) hx).2 hk
  rw [Q0,score0,score_shift,zero_add,sub_add_cancel] at hh
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left c 1)
    (by norm_num : (0:ℝ) ≤ 4)) ht.le).trans hh

def panelConstant := 12*(2*maxSpeed+1)+2

theorem panelConstant_ge : 1 ≤ panelConstant := by
  rw [panelConstant]
  linarith [maxSpeed_pos]

theorem pull_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν] {f : α → β}
    (h : MeasurePreserving f μ ν) (s : Set β) : μ.real (f ⁻¹' s) ≤ ν.real s :=
  ENNReal.toReal_mono (measure_ne_top ν s) (h.measure_preimage_le s)

def exception (m : ℕ) := panelConstant * exp (-((m:ℝ)^(0.24:ℝ)))

theorem exception_nonneg (m : ℕ) : 0 ≤ exception m :=
  mul_nonneg (zero_le_one.trans panelConstant_ge) (exp_pos _).le

theorem panel_bound (h : 0 < loss (1/4)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ t : ℝ≥0, (t:ℝ) ≤ (m:ℝ)^(1.245:ℝ) →
      ∀ x : ℤ, (clocks t).real {ξ | ¬Panel m ((m:ℝ)^(3/4:ℝ)) c t x ξ} ≤ exception m := by
  obtain ⟨c,hc,_,hf⟩ := far_lower_square h
  have hg := cone_gaussian maxSpeed_pos.le (by norm_num : (0.99 : ℝ) < 1)
    (by norm_num : (1/2:ℝ) < 0.501) (by norm_num : (1/8:ℝ)+1/2 < 1)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hf.and hg)
  refine ⟨min c 1,lt_min hc one_pos,min_le_right _ _,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually_ge_atTop T] with m hm hm' t hL x
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  let r := (m:ℝ)^(0.12:ℝ)
  have hr : 1 ≤ r := one_le_rpow hm₁ (by norm_num)
  have hr' : (m:ℝ)^(0.24:ℝ) ≤ m := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hm₁ (by norm_num : (0.24:ℝ) ≤ 1)
  have hd := (decision_bound_prob t m x).trans (exp_le_exp.mpr (neg_le_neg hr'))
  rcases lt_or_ge (t:ℝ) m with ht|ht
  · apply le_trans _ (hd.trans ?_)
    · apply measureReal_mono _ (measure_ne_top _ _)
      intro ξ hn ha
      exact hn ⟨ha,fun h' => (ht.not_ge h').elim,fun h' => (ht.not_ge h').elim⟩
    exact le_mul_of_one_le_left (exp_pos _).le panelConstant_ge
  have ht' : T ≤ t := hm'.trans (by exact_mod_cast ht)
  have ht₀ : 0 < (t:ℝ) := by linarith
  have ht₁ : r ≤ (t:ℝ)^(1/8:ℝ) := by
    exact (rpow_le_rpow_of_exponent_le hm₁ (show (0.12:ℝ) ≤ 1/8 by norm_num)).trans
      (rpow_le_rpow (by positivity) ht (by norm_num))
  have hf' := (hT _ ht').1 r hr ht₁
  have hg' := (hT _ ht').2 r hr ht₁
  have hbad := (measureReal_union_le _ _).trans (add_le_add hg' hf')
  have hp := (pull_bound (relabel_clocks (Equiv.addRight x) t) _).trans hbad
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add hd hp).trans ?_))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ξ hn
    by_contra hh
    have hgood : ConeAccurate t maxSpeed 0.99 (r*(t:ℝ)^(0.501:ℝ))
        (relabel (Equiv.addRight x) ξ) := by_contra fun hu => hh (.inr (.inl hu))
    apply hn (panel_of_shift ht₀ (by_contra fun hu => hh (.inl hu)) _
      (by_contra fun hu => hh (.inr (.inr hu))))
    intro y z hy hz
    apply (hgood y z hy hz).mono
    apply (mul_le_mul_of_nonneg_left (rpow_le_rpow t.coe_nonneg hL
      (by norm_num : (0:ℝ) ≤ 0.501)) (zero_le_one.trans hr)).trans
    unfold r
    rw [← rpow_mul (by positivity),← rpow_add (by positivity)]
    exact rpow_le_rpow_of_exponent_le hm₁ (by norm_num)
  have hs : r^2 = (m:ℝ)^(0.24:ℝ) := by
    unfold r
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  exact le_of_eq (by unfold exception panelConstant; rw [hs]; ring)

end
end KPZ.Barrier
