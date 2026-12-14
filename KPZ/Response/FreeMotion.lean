module

public import KPZ.Response.FreeCut

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Fields Intervals Calibration

private theorem free_iteration {t M : ℝ≥0} {α A D c R δ : ℝ} {E : ℝ≥0 → ℝ}
    (ht : 0 < t) (hM : maxSpeed ≤ M) (hc : 0 < c) (hα : α ≤ 1/2)
    (hgap : GapEstimate M A α (lowerFactor c))
    (hw : ∀ s : ℝ≥0, t ≤ s → 4*A*maxSpeed*angularWidth ((M+1)*s) ≤ angularWidth s)
    (hE : ∀ s, 0 ≤ E s) (hD : 0 ≤ D)
    (he : ∀ s, t ≤ s → E s + E (M*s) + E ((M+1)*s) ≤ D * beta s)
    (hr : 2*(1 + 2*D/lowerFactor c) ≤ R)
    (hp : ∀ s : ℝ≥0, t ≤ s → ∀ a b : ℝ, b-a = s →
      process.real {ξ | ¬Slab s c α (E s) (ξ (a,b))} ≤ δ) (k : ℕ) :
    process.real {ξ | ¬FreeCut t ((M+1)^k*t) R ξ} ≤ (3*(k:ℝ)+1)*δ := by
  have hm : 1 ≤ M := NNReal.coe_le_coe.mp (by simpa using maxSpeed_one.trans hM)
  induction k generalizing t with
  | zero =>
    rw [pow_zero,one_mul]
    have h₁ : E t ≤ D * beta t := by linarith only [he t le_rfl,hE (M*t),hE ((M+1)*t)]
    have h₂ : 1 + 2*D/lowerFactor c ≤ R := by
      have := lowerFactor_pos hc
      linarith only [hr,(show 0 ≤ 2*D/lowerFactor c by positivity)]
    apply le_trans _ ((hp t le_rfl 0 t (sub_zero _)).trans_eq (by norm_num))
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
    filter_upwards [free_terminal ht hc hα (hE t) h₁ h₂] with ξ hξ h
    exact mt hξ h
  | succ k ih =>
    let s := (M+1)*t
    let N := (M+1)^k*s
    have hts : t ≤ s := le_mul_of_one_le_left ht.le (by simp)
    have hs : s ≤ N := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp))
    have hh := ih (ht.trans_le hts) (fun r h => hw r (hts.trans h))
      (fun r h => he r (hts.trans h)) (fun r h => hp r (hts.trans h))
    have h₁ := hp t le_rfl 0 t (sub_zero _)
    have h₂ := hp _ (le_mul_of_one_le_left ht.le hm) t s
      (by unfold s; push_cast; ring)
    have h₃ := hp s hts 0 s (sub_zero _)
    have hb := (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
      ((measureReal_union_le _ _).trans (add_le_add h₃ hh)))
    rw [pow_succ,mul_assoc]
    apply le_trans _ (hb.trans_eq (by push_cast; ring))
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
    filter_upwards [free_step ht hM hs hc hα (hE t) hgap (hw _ le_rfl)
      hD (he _ le_rfl) hr] with ξ hξ h
    by_contra hn
    apply h
    apply hξ
    · exact by_contra fun e => hn (.inl (.inl e))
    · exact by_contra fun e => hn (.inl (.inr e))
    · exact by_contra fun e => hn (.inr (.inl e))
    · exact by_contra fun e => hn (.inr (.inr e))

/-- The free-path displacement estimate (cl-motion) at a geometric cut. -/
theorem free_motion (ha : AngularContraction) (hc : CenteredTail) (hg : BetaGrowth)
    (hs : SuperlinearLoss) :
    ∃ K : ℝ≥0, 2 ≤ K ∧ ∃ H C p δ : ℝ,
      1 ≤ H ∧ 0 < C ∧ 0 < p ∧ 0 < δ ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t:ℝ)^δ → ∀ k : ℕ,
        process.real {ξ | ¬FreeCut t (K^k*t) (H*u^p) ξ} ≤ (3*(k:ℝ)+1)*(C*exp (-u)) := by
  obtain ⟨c,hc₀,hslab⟩ := slab_bounds ha hc hg
  obtain ⟨M,hM,A,α,hα,hα',hgap,hw⟩ := large_cut ha hs hc₀
  obtain ⟨C,p,δ,hC,hp,hδ,h⟩ := hslab α hα hα'
  let H := 2*(1+2*(2*(M+1:ℝ)*C)/lowerFactor c)
  have hf := lowerFactor_pos hc₀
  have hH : 1 ≤ H := by
    unfold H
    linarith only [(show 0 ≤ 2*(2*(M+1:ℝ)*C)/lowerFactor c by positivity)]
  have hm : 1 ≤ M := NNReal.coe_le_coe.mp (by simpa using maxSpeed_one.trans hM)
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  obtain ⟨S,hS⟩ := eventually_atTop.mp hw
  refine ⟨M+1,by simpa [one_add_one_eq_two] using add_le_add_left hm 1,
    H,C,p,δ,hH,hC,hp,hδ,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop T,eventually_ge_atTop S]
    with t ht ht' ht'' u hu hu' k
  have hu₀ := zero_lt_one.trans_le hu
  apply free_iteration (E := slabError C p u) (D := 2*(M+1:ℝ)*C*u^p)
    ht hM hc₀ hα' hgap (fun s h => hS s (ht''.trans h)) _ (by positivity)
    (fun s h => error_sum (ht.trans_le h) hm hC hu p)
  · unfold H
    simp only [div_eq_mul_inv]
    linarith only [one_le_rpow hu hp.le]
  · intro s hts a b he
    apply ((cut_law he).measureReal_preimage
      (slab_measurable _ _ _ _).compl.nullMeasurableSet).le.trans
    exact hT _ (ht'.trans hts) _ hu (hu'.trans
      (rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr hts) hδ.le))
  · intro s
    have := beta_pos s
    unfold slabError
    positivity

end Response

end
end KPZ
