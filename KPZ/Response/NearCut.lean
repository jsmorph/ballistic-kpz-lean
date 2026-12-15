module

public import KPZ.Response.FreeDifference
public import KPZ.Response.LegalCut

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Fields Calibration Marks

namespace Motion

variable {t N M : ℝ≥0} {c α E F r R D u : ℝ}

/-- All free paths from the origin with score deficit at most r pass within
radius R of the origin at the prescribed cut. -/
def NearCut (t N : ℝ≥0) (r R : ℝ) (ξ : Timeline) : Prop :=
  ∀ y : ℤ, ∀ k : ℕ, passageScore 0 y (ξ (0,t)) = ↑k →
    (seed 0 (ξ (0,N)):ℝ) ≤ k + (seed y (ξ (t,N)):ℝ) + r → Fields.radius t y ≤ R

theorem nearCut_measurable (t N : ℝ≥0) (r R : ℝ) :
    MeasurableSet {ξ | NearCut t N r R ξ} := by
  simp only [NearCut,imp_iff_or_not,Set.ofPred_forall,Set.ofPred_or]
  refine MeasurableSet.iInter fun y => MeasurableSet.iInter fun k =>
    MeasurableSet.union (MeasurableSet.union (MeasurableSet.const _) ?_)
      (((passageScore_measurable _ _ _).preimage (measurable_pi_apply _)).compl)
  simp only [not_le]
  exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem centered_seed (t : ℝ≥0) (x : ℤ) (u : ℝ) :
    (clocks t).real {ω | speed*t + beta t*u < (seed x ω : ℝ)} ≤ exp 1 * exp (-u) := by
  have hh : (∫ ω, exp (1/beta t * ((seed 0 ω:ℝ) - speed*t)) ∂clocks t) ≤ exp 1 := by
    rcases eq_or_lt_of_le (show 0 ≤ t by positivity) with h|h
    · subst t
      rw [clocks_zero,integral_dirac,seed_empty,exp_le_exp]
      norm_num
    · exact seed_cost_mgf h
  have hb := beta_pos t
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (exp_pos _).le)
    (seed_centered_integrable (one_div_pos.mpr hb).le t) (exp u)
  have he : {ω | speed*t + beta t*u < (seed x ω : ℝ)} =
      relabel (Equiv.addRight x) ⁻¹' {ω | speed*t + beta t*u < (seed 0 ω : ℝ)} := by
    ext ω
    simp [seed_shift]
  rw [he,(relabel_clocks _ t).measureReal_preimage
    (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet,
    exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  refine le_trans ?_ (hm.trans hh)
  apply mul_le_mul_of_nonneg_left _ (exp_pos u).le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω h
  change exp u ≤ exp (1/beta t * ((seed 0 ω:ℝ) - speed*t))
  rw [exp_le_exp,one_div,le_inv_mul_iff₀ hb]
  exact le_sub_iff_add_le'.mpr (le_of_lt h)

def GoodSuffix (t N : ℝ≥0) (u : ℝ) (ξ : Timeline) : Prop :=
  ∀ y : ℤ, |(y:ℝ)| ≤ maxSpeed*t →
    (seed y (ξ (t,N)):ℝ) ≤ speed*↑(N-t) + beta (N-t)*u

theorem suffix_bound (ht : 1 ≤ t) (hN : t ≤ N) (u : ℝ) :
    process.real {ξ | ¬GoodSuffix t N u ξ} ≤
      (2*maxSpeed+1)*N*(exp 1 * exp (-u)) := by
  let S := window 0 ⌊maxSpeed*t⌋₊
  let E := fun y : ℤ => {ξ : Timeline | speed*↑(N-t) + beta (N-t)*u < (seed y (ξ (t,N)):ℝ)}
  have hN' := NNReal.coe_le_coe.mpr hN
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hm := maxSpeed_pos
  have hl := cut_law (show (N:ℝ)-t = ↑(N-t) from (NNReal.coe_sub hN).symm)
  have h (y : ℤ) : process.real (E y) ≤ exp 1 * exp (-u) := by
    have he : MeasurableSet {ω : Slice | speed*↑(N-t) + beta (N-t)*u < (seed y ω:ℝ)} :=
      measurableSet_lt measurable_const (by fun_prop)
    exact (hl.measureReal_preimage he.nullMeasurableSet).trans_le (centered_seed (N-t) y u)
  refine le_trans (measureReal_mono (s₂ := ⋃ y ∈ S, E y) ?_ (measure_ne_top _ _)) ((measureReal_biUnion_finset_le S E).trans
    ((Finset.sum_le_sum (fun y _ => h y)).trans ?_))
  · intro ξ hξ
    obtain ⟨y,hy,h⟩ : ∃ y : ℤ, |(y:ℝ)| ≤ maxSpeed*t ∧
        speed*↑(N-t) + beta (N-t)*u < (seed y (ξ (t,N)):ℝ) := by
      simpa [GoodSuffix,not_forall] using hξ
    have hy' : y ∈ S := by
      rw [mem_window,sub_zero,Nat.le_floor_iff (by positivity)]
      simpa using hy
    exact Set.mem_iUnion₂.mpr ⟨y,hy',h⟩
  · rw [Finset.sum_const,nsmul_eq_mul,window_card]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    push_cast
    linarith only [ht',hN',Nat.floor_le (by positivity : 0 ≤ maxSpeed*t),
      mul_le_mul_of_nonneg_left hN' hm.le]

theorem terminal (ht : 0 < t) (hN : t ≤ N) (hc : 0 < c) (hα : α ≤ 1/2) (hE : 0 ≤ E)
    (hd : E + F + beta (N-t)*u + r ≤ D * beta t)
    (hr : 1 + D/lowerFactor c ≤ R) :
    ∀ᵐ ξ ∂process, Slab t c α E (ξ (0,t)) → Slab N c α F (ξ (0,N)) →
      GoodSuffix t N u ξ → NearCut t N r R ξ := by
  filter_upwards [cut_depth 0 N] with ξ hξ h h' hs y k hk hk'
  have hy : passageScore 0 y (ξ (0,t)) ≠ ⊥ := by simp [hk]
  obtain ⟨hv,hl⟩ := h.lower ht hc hα hE hy
  have h₁ := (abs_le.mp (AccuratePair.iff.mp
    (h'.2.2.origin (y := 0) (by simp; positivity))).2).2
  simp only [shapeCost,Int.cast_zero,sub_self,zero_div,loss_zero,mul_zero,sub_zero,zero_add] at h₁
  have h₂ := hs y (h.1 _ hy)
  rw [NNReal.coe_sub hN] at h₂
  apply (radial_linear ht hv).trans
  apply le_trans _ hr
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (beta_pos _) (lowerFactor_pos hc)]
  rw [Q0,score0_eq hk] at hl
  rw [Q0] at h₁
  linarith only [hd,hl,h₁,h₂,hk',score0_le_seed (hξ 0) 0]

theorem seed_split {a b : ℝ} (hab : a ≤ b) (hb : b ≤ N) :
    ∀ᵐ ξ ∂process, ∀ x, ∃ y : ℤ, ∃ k : ℕ, passageScore x y (ξ (a,b)) = ↑k ∧
      seed x (ξ (a,N)) = k + seed y (ξ (b,N)) := by
  filter_upwards [concat hab hb,cut_consistent a b,cut_consistent b N,cut_depth a N]
    with ξ hj ha hb hd x
  rw [hj] at hd ⊢
  exact Legal.seed_attained (p := (ξ (a,b),ξ (b,N))) ⟨ha,hb,hd⟩ x

theorem step {A G : ℝ} (ht : 0 < t) (hM : maxSpeed ≤ M) (hN : (M+1)*t ≤ N)
    (hc : 0 < c) (hα : α ≤ 1/2) (hE : 0 ≤ E)
    (hgap : GapEstimate M A α (lowerFactor c))
    (hw : 4*A*maxSpeed*angularWidth ((M+1)*t) ≤ angularWidth t)
    (hD : 0 ≤ D) (hd : E + F + G + r ≤ D * beta t) (hr : 2*(1 + 2*D/lowerFactor c) ≤ R) :
    ∀ᵐ ξ ∂process, Slab t c α E (ξ (0,t)) →
      Slab (M*t) c α F (ξ (t,↑((M+1)*t))) →
      Slab ((M+1)*t) c α G (ξ (0,↑((M+1)*t))) →
      NearCut ((M+1)*t) N r R ξ → NearCut t N r R ξ := by
  let s := (M+1)*t
  have hts : (t:ℝ) ≤ s := NNReal.coe_le_coe.mpr (le_mul_of_one_le_left ht.le (by simp))
  have hs : (s:ℝ) ≤ N := NNReal.coe_le_coe.mpr hN
  filter_upwards [seed_split hts hs,cut_join t.coe_nonneg hts,seed_extend s.coe_nonneg hs]
    with ξ hj h₁ h₂ h hm hb hcut y k hk hk'
  obtain ⟨z,l,hl,heq⟩ := hj y
  obtain ⟨m,hm',hle⟩ := h₁ 0 y z k l hk hl
  have h₃ : (k:ℝ)+l ≤ m := by exact_mod_cast hle
  have h₄ : (m:ℝ) + (seed z (ξ (s,N)):ℝ) ≤ seed 0 (ξ (0,N)) := by
    exact_mod_cast h₂ _ _ _ hm'
  rw [heq,Nat.cast_add] at hk'
  have hz := hcut z m hm' (by change (_ : ℝ) ≤ (m:ℝ) + (seed z (ξ (s,N)):ℝ) + r; linarith)
  have hQ : Q0 t 0 y (ξ (0,t)) + Q0 (M*t) y z (ξ (t,s)) ≤ Q0 s 0 z (ξ (0,s)) + r := by
    rw [Q0,Q0,Q0,score0_eq hk,score0_eq hl,score0_eq hm']
    unfold s
    push_cast
    unfold s at hk' h₄
    linarith only [hk',h₄]
  have h₅ := h.radius_pair_slack hm hb ht hM hc hα hE hgap hw
    (y := y) (by simp [hk]) hQ hD hd
  linarith only [h₅,hz,hr]

end Motion

end Response

end
end KPZ
