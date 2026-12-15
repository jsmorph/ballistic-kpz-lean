module

public import KPZ.Response.NearCut

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Fields Calibration Marks

namespace Motion

variable {t N M : ℝ≥0} {α A D c R δ r u : ℝ} {E : ℝ≥0 → ℝ}

private theorem iteration (ht : 1 ≤ t) (hM : maxSpeed ≤ M) (hc : 0 < c) (hα : α ≤ 1/2)
    (hgap : GapEstimate M A α (lowerFactor c))
    (hw : ∀ s : ℝ≥0, t ≤ s → 4*A*maxSpeed*angularWidth ((M+1)*s) ≤ angularWidth s)
    (hE : ∀ s, 0 ≤ E s) (hD : 0 ≤ D)
    (he : ∀ s, t ≤ s → E s + E (M*s) + E ((M+1)*s) + r ≤ D * beta s)
    (he' : ∀ s, t ≤ s → s ≤ N → N ≤ (M+1)*s → E s + E N + beta (N-s)*u + r ≤ D * beta s)
    (hr : 2*(1 + 2*D/lowerFactor c) ≤ R)
    (hp : ∀ s : ℝ≥0, t ≤ s → ∀ a b : ℝ, b-a = s →
      process.real {ξ | ¬Slab s c α (E s) (ξ (a,b))} ≤ δ) (k : ℕ)
    (hk : (M+1)^k*t ≤ N) (hk' : N ≤ (M+1)*((M+1)^k*t)) :
    process.real {ξ | ¬NearCut t N r R ξ} ≤
      (3*(k:ℝ)+2)*δ + (2*maxSpeed+1)*N*(exp 1*exp (-u)) := by
  have hm : 1 ≤ M := NNReal.coe_le_coe.mp (by simpa using maxSpeed_one.trans hM)
  induction k generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hk hk'
    have h₁ : 1 + D/lowerFactor c ≤ R := by
      rw [mul_div_assoc] at hr
      linarith only [hr,div_nonneg hD (lowerFactor_pos hc).le]
    have h₂ := hp t le_rfl 0 t (sub_zero _)
    have h₃ := hp N hk 0 N (sub_zero _)
    have hb := (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add h₂ h₃)) (suffix_bound ht hk u))
    apply le_trans _ (hb.trans_eq (by push_cast; ring))
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
    filter_upwards [terminal (zero_lt_one.trans_le ht) hk hc hα (hE t)
      (he' _ le_rfl hk hk') h₁] with ξ hh h
    by_contra hn
    exact h (hh (by_contra fun e => hn (.inl (.inl e)))
      (by_contra fun e => hn (.inl (.inr e))) (by_contra fun e => hn (.inr e)))
  | succ k ih =>
    rw [pow_succ,mul_assoc] at hk hk'
    let s := (M+1)*t
    have hts : t ≤ s := le_mul_of_one_le_left (by positivity) (by simp)
    have hs : s ≤ N := (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp))).trans hk
    have hh := ih (ht.trans hts) (fun r h => hw r (hts.trans h))
      (fun r h => he r (hts.trans h)) (fun r h => he' r (hts.trans h))
      (fun r h => hp r (hts.trans h)) hk hk'
    have h₁ := hp t le_rfl 0 t (sub_zero _)
    have h₂ := hp _ (le_mul_of_one_le_left (by positivity) hm) t s
      (by unfold s; push_cast; ring)
    have h₃ := hp s hts 0 s (sub_zero _)
    have hb := (measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
      ((measureReal_union_le _ _).trans (add_le_add h₃ hh)))
    apply le_trans _ (hb.trans_eq (by push_cast; ring))
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
    filter_upwards [step (zero_lt_one.trans_le ht) hM hs hc hα (hE t)
      hgap (hw _ le_rfl) hD (he _ le_rfl) hr] with ξ hξ h
    by_contra hn
    exact h (hξ (by_contra fun e => hn (.inl (.inl e)))
      (by_contra fun e => hn (.inl (.inr e))) (by_contra fun e => hn (.inr (.inl e)))
      (by_contra fun e => hn (.inr (.inr e))))

private theorem uniform_error {s : ℝ≥0} {C : ℝ} (ht : 0 < t) (hs : t ≤ s)
    (hM : 1 ≤ M) (hC : 0 < C) (hu : 1 ≤ u) (p : ℝ) :
    let K := M+1
    let E := slabError C p u
    let D := (2*(K:ℝ)*C+K+1)*u^(max p 1)
    E s + E (M*s) + E (K*s) + beta t ≤ D * beta s ∧
    (s ≤ N → N ≤ K*s → E s + E N + beta (N-s)*u + beta t ≤ D * beta s) := by
  let K := M+1
  let V := u^(max p 1)
  have hu' := zero_lt_one.trans_le hu
  have hs' := ht.trans_le hs
  have hb := beta_pos s
  have hK : 1 ≤ K := by unfold K; simp
  have hK' : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hV : u ≤ V := by simpa [V] using rpow_le_rpow_of_exponent_le hu (le_max_right p 1)
  have hV' : u^p ≤ V := rpow_le_rpow_of_exponent_le hu (le_max_left _ _)
  have h₁ := (beta_mono ht hs).trans (le_mul_of_one_le_left hb.le (hu.trans hV))
  have h₂ : 2*(M+1:ℝ)*C*u^p ≤ 2*(K:ℝ)*C*V := by
    rw [show (M:ℝ)+1 = K by simp [K]]
    gcongr
  change slabError C p u s + slabError C p u (M*s) + slabError C p u (K*s) + beta t ≤
      (2*(K:ℝ)*C+K+1)*V*beta s ∧ (s ≤ N → N ≤ K*s → slabError C p u s +
        slabError C p u N + beta (N-s)*u + beta t ≤ (2*(K:ℝ)*C+K+1)*V*beta s)
  constructor
  · have he := (error_sum hs' hM hC hu p).trans (mul_le_mul_of_nonneg_right h₂ hb.le)
    have h₃ : 0 ≤ (K:ℝ)*V*beta s := by have := hu.trans hV; positivity
    linarith only [he,h₁,h₃]
  intro hN hN'
  have h₃ := (beta_mono (hs'.trans_le hN) hN').trans (beta_scale_upper hs' hK)
  have h₄ : beta (N-s) ≤ beta N := by
    rcases hN.eq_or_lt with rfl|hlt
    · simpa [show beta 0 = 1 by simp [beta,tilt]] using beta_one_le s
    · exact beta_mono (tsub_pos_of_lt hlt) tsub_le_self
  have h₅ := mul_le_mul (h₄.trans h₃) hV hu'.le (by positivity)
  have h₆ := (beta_mono hs' hN).trans h₃
  have h₇ := mul_le_mul (add_le_add h₆ h₃) hV' (by positivity) (by positivity)
  unfold slabError
  linarith only [mul_le_mul_of_nonneg_left h₇ hC.le,h₅,h₁]

/-- The displacement part of (cl-motion) at every fixed cut, including
all paths with slack at most the fluctuation scale of the initial piece. -/
theorem near_free_motion (ha : AngularContraction) (hc : Fields.CenteredTail) (hg : BetaGrowth)
    (hs : SuperlinearLoss) :
    ∃ H C p δ : ℝ, 1 ≤ H ∧ 0 < C ∧ 0 < p ∧ 0 < δ ∧
      ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ (t:ℝ)^δ → ∀ N : ℝ≥0, t ≤ N →
        process.real {ξ | ¬NearCut t N (beta t) (H*u^p) ξ} ≤ C*N*exp (-u) := by
  obtain ⟨c,hc₀,hslab⟩ := slab_bounds ha hc hg
  obtain ⟨M,hM,A,α,hα,hα',hgap,hw⟩ := large_cut ha hs hc₀
  obtain ⟨C,p,δ,hC,_,hδ,h⟩ := hslab α hα hα'
  let K := M+1
  let D := 2*(K:ℝ)*C+K+1
  let H := 2*(1+2*D/lowerFactor c)
  have hf := lowerFactor_pos hc₀
  have hD : 0 < D := by unfold D; positivity
  have hH : 1 ≤ H := by
    unfold H
    linarith only [(show 0 ≤ 2*D/lowerFactor c by positivity)]
  have hm : 1 ≤ M := NNReal.coe_le_coe.mp (by simpa using maxSpeed_one.trans hM)
  have hK : 2 ≤ K := by simpa [K,one_add_one_eq_two] using add_le_add_left hm 1
  have hp := zero_lt_one.trans_le (le_max_right p 1)
  have hv := maxSpeed_pos
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  obtain ⟨S,hS⟩ := eventually_atTop.mp hw
  refine ⟨H,5*C+(2*maxSpeed+1)*exp 1,max p 1,δ,hH,by positivity,hp,hδ,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop T,eventually_ge_atTop S]
    with t ht ht' ht'' u hu hu' N hN
  have ht₀ := zero_lt_one.trans_le ht
  have hu₀ := zero_lt_one.trans_le hu
  obtain ⟨k,s,hts,hs,he,hk⟩ := geometric_cover ht hN hK
  have h₁ : K^k*t ≤ N := (mul_le_mul_of_nonneg_left hts (by positivity : 0 ≤ K^k)).trans_eq he
  have h₂ : N ≤ K*(K^k*t) :=
    he.symm.trans_le ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ K^k)).trans_eq (by ring))
  refine (iteration (E := slabError C p u) (D := D*u^(max p 1)) (u := u) (δ := C*exp (-u))
    ht hM hc₀ hα' hgap (fun v h => hS v (ht''.trans h)) ?_ (by positivity)
    (fun v h => (uniform_error (N := N) ht₀ h hm hC hu p).1)
    (fun v h => (uniform_error ht₀ h hm hC hu p).2) ?_ ?_ k h₁ h₂).trans ?_
  · intro v
    have := beta_pos v
    unfold slabError
    positivity
  · unfold H
    simp only [div_eq_mul_inv]
    linarith only [one_le_rpow hu hp.le]
  · intro v htv a b he
    apply ((cut_law he).measureReal_preimage
      (slab_measurable _ _ _ _).compl.nullMeasurableSet).le.trans
    exact hT _ (ht'.trans htv) _ hu (hu'.trans
      (rpow_le_rpow t.coe_nonneg (NNReal.coe_le_coe.mpr htv) hδ.le))
  · have h₃ : 1 ≤ (N:ℝ) := by exact_mod_cast ht.trans hN
    linarith only [mul_le_mul_of_nonneg_right
      (show 3*(k:ℝ)+2 ≤ 5*N by linarith) (show 0 ≤ C*exp (-u) by positivity)]

end Motion

end Response

end
end KPZ
