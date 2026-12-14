module

public import KPZ.Witness.Refine
public import KPZ.Witness.Translate
public import KPZ.UniformScores

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

open Topology Real
open scoped NNReal

def cheap (b δ : ℝ) (n : ℕ) : Target where
  hit r := ∃ (y : ℤ) (k : ℕ), Leg r 0 y k ∧ profile b*n + middle b * (y-b*n) - k < δ*n
  mono := by
    rintro r s h ⟨y,k,hk,he⟩
    exact ⟨y,k,hk.mono h,he⟩

theorem cheap_limit {b δ : ℝ} (hb : |b| < 1) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (clocks n).real {ω | (cheap b δ n).arrived ω}) atTop (𝓝 1) := by
  obtain ⟨q,hq,hq'⟩ := exists_between hb
  obtain ⟨C,_,hC⟩ := interior_scores hq' zero_lt_one
  have hg := (profile_continuousAt hb).tendsto.comp (roundX b)
  have hm := ((roundX b).sub_const b).const_mul (middle b)
  have hs := (shapeError_sublinear.comp tendsto_natCast_atTop_atTop).const_mul C
  have hd := ((hg.const_sub (profile b)).add hm).add hs
  rw [sub_self,sub_self,mul_zero,mul_zero,add_zero,add_zero] at hd
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop C).const_sub 1
  rw [sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2,(roundX b).abs.eventually_le_const hq,
      hd.eventually (gt_mem_nhds hδ)] with n hn hx he
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    let x := ⌊(n : ℝ)*b⌋
    have hdir : |(x : ℝ)| ≤ q*n := by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at hx
      exact hx
    have hu : (clocks n).real (interiorFailure q n C) ≤ C/n := by
      simpa [rpow_neg hp.le,div_eq_mul_inv] using hC n (by exact_mod_cast hn)
    apply (sub_le_sub le_rfl hu).trans
    rw [← probReal_compl_eq_one_sub (interiorFailure_measurable _ _ _)]
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    have ha : Accurate x n C ω := by_contra fun h => hω ⟨x,hdir,h⟩
    obtain ⟨k,hk,her⟩ := ha
    obtain ⟨B,w,hw,hy,hs⟩ := score_has_path hk
    refine ⟨B,x,k,⟨w,hw,hy,hs.ge⟩,?_⟩
    change profile b - profile ((x:ℝ)/n) + middle b * (x/n-b) + C * (shapeError n / n) < δ at he
    rw [scoreShape,abs_le] at her
    have hm := mul_lt_mul_of_pos_right he hp
    rw [add_mul,add_mul,sub_mul,mul_assoc (middle b),sub_mul,mul_assoc C,
      div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'] at hm
    linarith
  · exact Eventually.of_forall fun _ =>
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

namespace Grid

variable {G : Grid} {K r p : ℝ} {D n : ℕ}

theorem cheap_bound (h : G.Fine K r) (hp : 0 ≤ p) (hs : 196^16*(2*p) < 1)
    (hD : 4 ≤ D) (hn : D*(2*G.L) < n) (B : Box) (hu : TestsSmall G.b G.s K r p G.L B) :
    (historyLaw B n).real {w | (cheap G.b (r/(8*G.L)) n).hit w} ≤
      ∑' k, countBound (2*p) (k+D) := by
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
    (n * (B.card : ℝ)^2)).const_add (∑' k, countBound (2*p) (k+D))
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with d hd
  let J := { G with d := d, hd := hd }
  have hf : J.Fine K r := ⟨h.one,h.slope,h.exit,h.score,h.plus,h.minus⟩
  let μ := historyLaw B (d : ℝ≥0)⁻¹
  have hτ : (J.d : ℝ≥0)*(d : ℝ≥0)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hb := many_tail (μ := μ) (a := 0) (0,0) D (by positivity : 0 ≤ 2*p) hs
    (J.extensible K r) (fun z => test_le hf hτ hu z (n*d))
  apply (refine_bound B n d hd _).trans
  apply add_le_add _ le_rfl
  apply le_trans _ hb
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ticks_length μ (n*d)] with rs hl
  rintro ⟨ht,y,k,hk,he⟩
  exact crowded hf hD hn hl ht hk he

theorem cheap_zero (h : G.Fine K r) (hp : 0 ≤ p) (hs : 196^16*(2*p) < 1)
    (hu : ∀ B, TestsSmall G.b G.s K r p G.L B) :
    Tendsto (fun n : ℕ => (clocks n).real {ω | (cheap G.b (r/(8*G.L)) n).arrived ω})
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h₀ => Eventually.of_forall fun _ => h₀.trans_le measureReal_nonneg,?_⟩
  intro ε hε
  obtain ⟨D,hD,ht⟩ := ((eventually_ge_atTop 4).and
    ((tendsto_sum_nat_add (countBound (2*p))).eventually (gt_mem_nhds hε))).exists
  filter_upwards [eventually_gt_atTop (D*(2*G.L))] with n hn
  apply lt_of_le_of_lt _ ht
  apply le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    ((cheap G.b (r/(8*G.L)) n).hit_limit n))
  exact Eventually.of_forall fun B => cheap_bound h hp hs hD hn B (hu B)

theorem no_fine_scale (h : G.Fine K r) (hp : 0 ≤ p) (hs : 196^16*(2*p) < 1)
    (hr : ∀ᶠ B : Box in atTop, (grid 1 G.L).real {ω | RareTest G.b K G.s (slices ω B)} ≤ p)
    (hf : ∀ m : ℝ, m = slopePlus G.b ∨ m = slopeMinus G.b →
      ∀ᶠ B : Box in atTop, (grid 1 (3*G.L)).real {ω |
        FreeFast 0 G.b (6*G.s) m (r/2) (slices ω B)} ≤ p/2) : False := by
  have hd : 0 < r/(8*G.L) := div_pos h.pos (by have := G.hL; positivity)
  exact one_ne_zero (tendsto_nhds_unique (cheap_limit G.hb hd)
    (cheap_zero h hp hs fun B => testsSmall B hr hf))

end Grid

end
end KPZ.Witness
