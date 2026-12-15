module

public import KPZ.Response.SquareBlocks
public import KPZ.Response.ApproximateAdditivity
public import KPZ.Response.ProfileMoments

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

variable {P : Measure Heights} {a b R : ℕ} {ε : ℝ}

theorem MixedAt.moments (h : MixedAt P R ε) (h₂ : ∀ i, MemLp (walk i) 2 P)
    (ht : ∀ i, MeasurePreserving (translate i) P P) (hr : a+b ≤ R) :
    |spatialMoment P (a+b) - spatialMoment P a - spatialMoment P b| ≤ 2*ε := by
  have hs : (a:ℤ) ∈ window 0 R := by rw [mem_window]; omega
  have hk : (a:ℤ)+b ∈ window 0 R := by rw [mem_window]; omega
  have hprice := h _ _ hs hk (by omega) {0} (Finset.singleton_nonempty _)
    (fun _ => 0) (fun _ _ => by simp) (fun _ => 0)
  simp only [pricedMax,Finset.sup'_singleton,Function.comp_apply,walk_zero,add_zero,
    zero_sub] at hprice
  have hi := (h₂ a).integrable_sq
  have hj := (h₂ (a+b)).integrable_sq
  have hx : Integrable (fun x => (segment a b x)^2) P :=
    ((h₂ (a+b)).sub (h₂ a)).integrable_sq
  have he : spatialMoment P (a+b) - spatialMoment P a - spatialMoment P b =
      -2 * ∫ x, -walk a x * (walk (a+b) x - walk a x) ∂P := by
    rw [← segment_moment ht a b,spatialMoment,spatialMoment,Nat.cast_add,
      ← integral_sub' hj hi,← integral_sub (hj.sub hi) hx,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.sub_apply,segment,increment]
    ring
  rw [he,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left hprice (by norm_num)

private theorem spatialMoment_nonneg (P : Measure Heights) (m : ℕ) :
    0 ≤ spatialMoment P m := integral_nonneg fun _ => sq_nonneg _

theorem MixedPrices.variance_rate (h : MixedPrices P) (hg : BetaGrowth) (hd : Diffusive P)
    (ht : ∀ i, MeasurePreserving (translate i) P P) :
    ∃ V : ℝ≥0, VarianceRate P V := by
  obtain ⟨_,_,h'⟩ := hd 2 (by decide)
  have hmem (i : ℤ) : MemLp (walk i) 2 P := by simpa using (h' i).finite
  obtain ⟨d,δ,E,hd',hδ,hE,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and h)
  let C := 2*E*(N+2)
  have hC : 0 < C := by unfold C; positivity
  have he (a b : ℕ) : |spatialMoment P (a+b) - spatialMoment P a - spatialMoment P b| ≤
      C * (a+b:ℕ) * ((a+b:ℕ):ℝ)^(-δ) := by
    by_cases hz : a+b = 0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp hz
      simp [spatialMoment]
    have ha : 1 ≤ ((a+b:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ a+b by omega)
    obtain ⟨n,hn,h₁,h₂⟩ := width_cut hg (hN N le_rfl).1 ha
    obtain ⟨hn',hm⟩ := hN n hn
    have hr : a+b ≤ ⌊(n:ℝ)^d*spatialWidth n⌋₊ := Nat.le_floor
      (h₁.trans (le_mul_of_one_le_left (width_pos_nat hn').le
        (one_le_rpow (by exact_mod_cast hn') hd'.le)))
    apply (hm.moments hmem ht hr).trans
    have hs : ((a+b:ℕ):ℝ) ≤ n := h₁.trans (by simpa using spatialWidth_le n)
    have hl := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha) hs (neg_nonpos.mpr hδ.le)
    calc
      _ ≤ 2 * (E * ((N+2) * ((a+b:ℕ):ℝ)) * ((a+b:ℕ):ℝ)^(-δ)) := by gcongr
      _ = _ := by unfold C; ring
  obtain ⟨V,A,hA,hv⟩ := approximate_additivity hC hδ he
  have hv' : 0 ≤ V := by
    have hl := (((tendsto_rpow_neg_atTop hδ).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul A).const_add V
    rw [mul_zero,add_zero] at hl
    apply ge_of_tendsto hl
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (n:ℝ))
    simp only [Function.comp_apply]
    linarith [spatialMoment_nonneg P n,(abs_le.mp (hv n)).2]
  exact ⟨⟨V,hv'⟩,δ,A,hδ,hA,fun m _ => hv m⟩

end Response

end
end KPZ
