module

public import KPZ.Slabs.Timed

@[expose] public section

namespace KPZ.Slabs

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Fields Calibration Intervals Geodesics Intrinsic KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {t u : Time} {F : Passage} {η : ℝ} {ν : FieldLaw} {n k : ℕ}
  {r : ℕ → ℝ≥0} {T : ℝ≥0}

open Comparison Comparison.Endpoint Comparison.Motion Comparison.Shape

def interval (m : ℕ) : C((Time × Time × ℝ × ℝ) × Passage,ℝ × ℝ) :=
  ⟨fun z =>
    (z.1.2.2.1 * window m z.1.1 z.2 - z.1.2.2.2,
      z.1.2.2.1 * window m z.1.2.1 z.2 + z.1.2.2.2),by
    have h₀ := (continuous_window m).comp
      (continuous_fst.fst.prodMk (continuous_snd (Y:=Passage) (X:=Time × Time × ℝ × ℝ)))
    have h₁ := (continuous_window m).comp
      (continuous_fst.snd.fst.prodMk (continuous_snd (Y:=Passage) (X:=Time × Time × ℝ × ℝ)))
    exact ((continuous_fst.snd.snd.fst.mul h₀).sub continuous_fst.snd.snd.snd).prodMk
      ((continuous_fst.snd.snd.fst.mul h₁).add continuous_fst.snd.snd.snd)⟩

def params (t : Time) (x : ℝ≥0) := (time t 0 x,time t 1 x,factor x,margin x)

theorem params_limit (t : Time) : Tendsto (params t) atTop (𝓝 (t,t,(1:ℝ),(0:ℝ))) :=
  (time_limit t 0).prodMk_nhds ((time_limit t 1).prodMk_nhds (factor_limit.prodMk_nhds margin_limit))

theorem agree (t : Time) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ r : ℝ, 1 ≤ r → ∀ m : ℕ, C*r^p*(1+t.val) ≤ m →
      ∀ b : ℕ, ∀ᶠ x in atTop, Except process (C*exp (-r)) (fun ρ =>
        window m (time t b x) (base x ρ) = Free.best (cut t b x) (beta (index x)) ρ) := by
  obtain ⟨C,p,hC,hp,hl⟩ := localization estimates (le_refl (1:ℝ))
  refine ⟨C,p,hC,hp,?_⟩
  intro r hr m hm b
  have ht := tendsto_subtype_rng.mp (time_limit t b)
  filter_upwards [time_eq t b,index_large.eventually_gt_atTop 0,(cut_large t b).eventually_gt_atTop 0,
    ht.eventually_le_const (show t.val < 1+t.val by linarith)] with x he hn hk hu
  rw [he] at hu
  have h₀ : (1:ℝ≥0) ≤ cut t b x := by exact_mod_cast hk
  have hv : (0:ℝ≥0) < index x := by exact_mod_cast hn
  have ht' : 1 ≤ 1+t.val := le_add_of_nonneg_right (le_of_lt t.2)
  have hh : (↑(cut t b x:ℝ≥0):ℝ) ≤ (1+t.val)*↑(index x:ℝ≥0) := by
    rw [NNReal.coe_natCast,NNReal.coe_natCast]
    exact (div_le_iff₀ (by positivity : 0 < (index x:ℝ))).mp hu
  have hw := compare_width (zero_lt_one.trans_le h₀) hv ht' hh
  apply (hl gridTimes countable_grid _ h₀ r hr).eventually
  filter_upwards [(Free.law_start _).quasiMeasurePreserving.ae (finite_depth (cut t b x))] with ρ hd h
  unfold window base
  rw [dilate_field _ _ _ (k:=cut t b x) (by rw [he,mul_div_cancel₀ _ (by positivity)])]
  refine Free.window_best hk (spatialWidth_pos hv) (beta_pos _) (hd 0) h ?_
  have hcr := zero_lt_one.trans_le hC
  have hr' := zero_lt_one.trans_le hr
  apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C*r^p)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hm (spatialWidth_pos hv).le

theorem bracket (t : Time) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ x in atTop, Except process ε (fun ρ =>
      sample t x ρ ∈ Icc (interval m (params t x,base x ρ)).1
        (interval m (params t x,base x ρ)).2) := by
  intro ε hε
  obtain ⟨C,p,hC,_,h⟩ := agree t
  have hh := tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at hh
  obtain ⟨u,hu,he⟩ := ((eventually_ge_atTop 1).and (hh.eventually_lt_const (half_pos hε))).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C*u^p*(1+t.val))] with m hm
  filter_upwards [h u hu m hm 0,h u hu m hm 1] with x hl hr
  apply ((hl.and hr).mono (by linarith only [he] : C*exp (-u)+C*exp (-u) ≤ ε)).eventually
  filter_upwards [sandwich t x] with ρ hρ ⟨hh,hg⟩
  simp only [interval,params,ContinuousMap.coe_mk,hh,hg,mem_Icc]
  exact hρ

end
end KPZ.Slabs
