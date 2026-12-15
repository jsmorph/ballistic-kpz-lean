module

public import KPZ.Response.VerticalSaving

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

namespace Force

open Fields

variable {t : ℝ≥0} {D H : ℝ}

def Compact (t : ℝ≥0) (D : ℝ) (J : Box) := ∀ x ∈ J, |(x:ℝ)| ≤ D * spatialWidth t

theorem compact_cost (ha : AngularContraction) (hD : 0 < D) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ z : ℝ, |z| ≤ 2*D*spatialWidth t →
      |z/t| ≤ 0.99 ∧ t*loss (z/t) ≤ M * beta t := by
  obtain ⟨n,h⟩ := comparison ha (by positivity : 0 < 4*D)
  refine ⟨2^n,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t ht hp z hz
  have hp' := NNReal.coe_pos.mpr hp
  have hs : 0 < t/2^n := by positivity
  have h₁ : |z/t| ≤ 2*D*angularWidth t := by
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp',mul_assoc,mul_comm (angularWidth t)]
    exact hz
  have h₂ := angularWidth_le_one hs
  have h₃ : |z/t| ≤ angularWidth (t/2^n) := by linarith only [h₁,ht.1,angularWidth_pos hs]
  have h₄ := (loss_mono ⟨abs_nonneg _,h₃.trans h₂⟩ (width_mem (beta_div_pos hs).le) h₃).trans
    (loss_width_le (beta_div_pos hs).le)
  rw [loss_abs,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,div_div_eq_mul_div] at h₄
  refine ⟨by linarith only [h₁,ht.1,h₂],?_⟩
  rw [le_div_iff₀ hp',mul_comm] at h₄
  apply h₄.trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (beta_mono hs (div_le_self hp.le
    (one_le_pow₀ (by norm_num)))) (by positivity)

theorem compact_crossing (ha : AngularContraction) (hk : LocalKernel 0.99) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ J, Compact t D J →
      1/2 ≤ (clocks t).real (allPairs J J (speed*t-C*beta t)) := by
  let T := window 0 ⌈1+D⌉₊
  have ht' : 0 < (T.card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show T.Nonempty from ⟨0,by simp [T]⟩)
  obtain ⟨M,hM,h₁⟩ := compact_cost ha hD
  obtain ⟨A,hA,h₂⟩ := local_error hk (by positivity : 0 < 1/2/(T.card:ℝ))
  refine ⟨2*M+A,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,h₁,h₂] with t ht h₁ h₂ J hJ
  let E (j : ℤ) := {ω | ¬cellAccurate t 0.99 (A*beta t) j ω}
  have he : (clocks t).real (⋃ j ∈ T, E j) ≤ 1/2 := by
    apply (measureReal_biUnion_finset_le _ _).trans
    apply (Finset.sum_le_sum (s := T) (fun j _ => h₂ j)).trans
    rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ ht'.ne']
  rw [show (1:ℝ)/2 = 1-1/2 by norm_num]
  apply lower_by_failure _ (measurable_allPairs _ _ _) he
  filter_upwards [clocks_consistent t,finite_depth t] with ω hc hd
  intro hn
  by_contra he'
  apply hn
  intro x hx y hy
  have hm := cellSize_pos ht
  have hw := spatialWidth_pos ht
  have hj := mem_cell hm x
  have hh := cell_index_bound hm hj hw (Nat.le_ceil _)
  have hi : x / (cellSize t : ℤ) ∈ T := by
    rw [mem_window,sub_zero,← Nat.cast_le (α := ℝ),cast_abs_int]
    exact (hh.trans (add_le_add_right ((div_le_iff₀ hw).mpr (hJ x hx)) _)).trans (Nat.le_ceil _)
  have h : cellAccurate t 0.99 (A*beta t) (x / (cellSize t : ℤ)) ω :=
    by_contra fun h => he' (Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨hi,h⟩⟩)
  obtain ⟨h₃,h₄⟩ := h₁ ((y:ℝ)-x) ((abs_sub _ _).trans (by
    linarith only [hJ x hx,hJ y hy]))
  obtain ⟨k,hk,hl⟩ := h x hj y h₃
  exact of_score hc (hd x) hk (by
    linarith only [(abs_le.mp hl).2,h₄,mul_pos hM (beta_pos t)])

theorem compact_gain (ha : AngularContraction) (hg : BetaGrowth) (hk : LocalKernel 0.99)
    (hD : 0 < D) (hH : 0 < H) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ J, Compact t D J → 0 ∈ J →
      p ≤ (clocks t).real (allPairs J J (speed*t+H*beta t)) := by
  obtain ⟨C,hC,hc⟩ := compact_crossing ha hk (by positivity : 0 < 4*D)
  obtain ⟨p,hp,hv⟩ := vertical hg hk ha (by positivity : 0 < 2*(2*C+H))
  have ht : Tendsto (fun t : ℝ≥0 => t/4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have ht' : Tendsto (fun t : ℝ≥0 => t/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  refine ⟨1/2*p*(1/2),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,ht.eventually hc,ht'.eventually hv] with t h hc hv J hJ h₀
  have hw := width_div h (by norm_num : (1:ℝ≥0) ≤ 4)
  have hb := beta_div h (by norm_num : (1:ℝ≥0) ≤ 2)
  norm_num only [NNReal.coe_ofNat] at hw hb
  have hs : Compact (t/4) (4*D) J := by
    intro x hx
    exact (hJ _ hx).trans ((mul_le_mul_of_nonneg_left hw hD.le).trans_eq (by ring))
  have hβ := beta_mono (show 0 < t/4 by positivity)
    (div_le_self h.le (by norm_num : (1:ℝ≥0) ≤ 4))
  have he : speed*t+H*beta t ≤
      speed*(t/4:ℝ≥0)-C*beta (t/4) + (speed*(t/2:ℝ≥0) + 2*(2*C+H)*beta (t/2)) +
      (speed*(t/4:ℝ≥0)-C*beta (t/4)) := by
    simp only [NNReal.coe_div,NNReal.coe_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hβ hC.le,
      mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*C+H)]
  have hh := bridge hp.le (hc J hs) hv h₀ he
  rw [show t/4 + t/2 + t/4 = t by ring] at hh
  exact hh

end Force

end Response

end
end KPZ
