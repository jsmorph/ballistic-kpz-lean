module

public import KPZ.Barrier.Mean
public import KPZ.PressureBlocks.Trip

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Real Fields PressureBlocks
noncomputable section

variable {n : ℕ} {t : ℝ≥0} {r s k q R : ℝ} {x y : ℤ} {U : Set ℤ} {S : Box}

theorem band_le_square (hR : R ≤ n) (hS : S ⊆ band 0 (R*n)) :
    S ⊆ band 0 ((n:ℝ)^2) := by
  intro x hx
  rw [mem_band,sq]
  exact (mem_band.mp (hS hx)).trans (mul_le_mul_of_nonneg_right hR (by positivity))

theorem slab_full (n : ℕ) : MeasurePreserving (slab 0 n) (grid 1 n) (clocks n) := by
  simpa using slab_law (Nat.zero_le n) le_rfl

private theorem endpoints_likely (hR : 0 ≤ R) (h : 0 < loss (1/4)) {p : ℝ} (hp : 0 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (clocks n).real {ξ | ¬(ConeAccurate n R 0.99 ((n:ℝ)^(0.51:ℝ)) ξ ∧
        ∀ x ∈ outer n, Panel n ((n:ℝ)^(3/4:ℝ)) c n x ξ)} ≤ p := by
  obtain ⟨c,hc,_,hb⟩ := panel_bound h
  have ha := cone_accuracy hR (by norm_num : (0.99 : ℝ) < 1) zero_lt_one
    (by norm_num : (0.005:ℝ)+1/2 < 0.51) (by norm_num)
  have hd := (tendsto_one_div_atTop_nhds_zero_nat).eventually (gt_mem_nhds (half_pos hp))
  refine ⟨c,hc,?_⟩
  filter_upwards [hb,hd,eventually_ge_atTop 10,
    (tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually ha,
    polynomial_decay (by norm_num : (0:ℝ) < 0.24) zero_lt_one panelConstant 4 1,
    polynomial_decay (by norm_num : (0:ℝ) < 0.005) zero_lt_one (6*(2*R+1)) 0 1] with
    n hb hd hn ha he hg
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  simp only [NNReal.coe_natCast,one_mul] at ha
  specialize ha _ (one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 0.005)) le_rfl
  rw [pow_one,neg_one_mul] at he
  rw [pow_one,pow_zero,mul_one,neg_one_mul] at hg
  let F (x : ℤ) := {ξ | ¬Panel n ((n:ℝ)^(3/4:ℝ)) c n x ξ}
  have hf (x) : (clocks n).real (F x) ≤ exception n :=
    hb n (by rw [NNReal.coe_natCast]; simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hn' (by norm_num : (1:ℝ) ≤ 1.245)) x
  have hF : (clocks n).real (⋃ x ∈ outer n, F x) ≤ 1 / (n:ℝ) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    refine (Finset.sum_le_sum (fun x _ => hf x)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (outer_card hn))
      (exception_nonneg _)).trans ?_
    rw [Nat.cast_pow,exception,← mul_assoc,mul_comm _ panelConstant]
    exact he
  refine le_trans ?_ ((measureReal_union_le _ _).trans
    ((add_le_add (ha.trans hg) hF).trans (by linarith)))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ξ hn
  by_contra hh
  exact hn ⟨by_contra fun h => hh (.inl h),fun x hx =>
    by_contra fun h => hh (.inr (Set.mem_iUnion₂.mpr ⟨x,hx,h⟩))⟩

theorem choose_pair (hR : 0 ≤ R) (h : 0 < loss (1/4)) (hq : q < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, r < c*n →
      ∀ (S : Box) (U : Set ℤ), S ⊆ band 0 (R*n) →
      (grid 1 n).real {ω | ¬Passage ω S U r} ≤ q →
      ∃ x ∈ S, ∃ y ∈ U, dist x y ≤ (n:ℝ)/4 ∧ shapeCost n x y ≤ r + (n:ℝ)^(0.51:ℝ) := by
  obtain ⟨c,hc,he⟩ := endpoints_likely hR h (half_pos (sub_pos.mpr hq))
  refine ⟨4*c,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop R] with
    n he hn hR' r hr S U hS hf
  let E (ξ : Slice) := ConeAccurate n R 0.99 ((n:ℝ)^(0.51:ℝ)) ξ ∧
    ∀ x ∈ outer n, Panel n ((n:ℝ)^(3/4:ℝ)) c n x ξ
  have h₀ : ∃ ω : Sample n, Passage ω S U r ∧ E (slab 0 n ω) := by
    by_contra h₀
    have hs : Set.univ ⊆ {ω : Sample n | ¬Passage ω S U r} ∪ slab 0 n ⁻¹' {ξ | ¬E ξ} := by
      intro ω _
      exact or_iff_not_imp_left.mpr fun hp hg => h₀ ⟨ω,by_contra hp,hg⟩
    have ha := (measureReal_mono hs (measure_ne_top (grid 1 n) _)).trans
      ((measureReal_union_le _ _).trans (add_le_add hf ((pull_bound (slab_full n) _).trans he)))
    rw [probReal_univ] at ha
    linarith
  obtain ⟨ω,⟨D,P,hP,hx,hy,hl⟩,ha,hb⟩ := h₀
  let x := P.site 0
  let y := P.site n
  have hB := hb x (outer_start (band_le_square hR' hS) hx)
  have hp : Passage ω {x} {y} r := ⟨D,P,hP,rfl,rfl,hl⟩
  have hu := hp.score hB.bound.finite
  have hd : dist x y ≤ (n:ℝ)/4 := by
    by_contra! hd
    have H := hB.far (by simp) y (by simpa only [NNReal.coe_natCast] using hd)
    rw [NNReal.coe_natCast] at H
    exact hr.not_ge (H.trans hu)
  refine ⟨x,hx,y,hy,hd,?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hx' := mem_band.mp (hS hx)
  rw [sub_zero] at hx'
  have he := ha x y (by rw [NNReal.coe_natCast]; exact hx')
    (by rw [NNReal.coe_natCast,abs_div,abs_of_pos hn',div_le_iff₀ hn']; unfold dist at hd; linarith)
  have h₁ := (abs_le.mp (AccuratePair.iff.mp he).2).1
  linarith only [h₁,hu]

end
end KPZ.Barrier
