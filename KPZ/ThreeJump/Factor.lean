module

public import KPZ.ThreeJump.Kink

@[expose] public section

namespace KPZ.ThreeJump

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Jump
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {a b c p q r s x y z u R A B C K : ℝ} {w : Pair}

open Set

private theorem gain_le {f g : Line}
    (hf : Bound canonicalHeight canonicalWidth C r τ u (addDrift f w) y)
    (hg : Bound canonicalHeight canonicalWidth C r τ u (addDrift g w) y)
    (he : ∀ x, |x-y| ≤ C*u^r*canonicalWidth τ → f x - f y = g x - g y) :
    gain τ f y w ≤ gain τ g y w := by
  obtain ⟨⟨x,hx⟩,_⟩ := TiltLaw.best hf.stable y
  have hh := (TiltLaw.best hg.stable y).2 (mem_range_self x)
  have hs := he x (hf.optimizer (sub_left_inj.mp hx))
  simp only [TiltLaw.candidate,offer,addDrift,ContinuousMap.add_apply] at hx hh
  linarith only [hs,hx,hh]

private theorem slope_lipschitz {L : ℝ≥0} (hp : |p| ≤ L) (hq : |q| ≤ L) (R : ℝ) :
    LipschitzWith (L+L) (Jump.slope (-R) 0 R p q) :=
  (segment_lipschitz _ _ hp).add (segment_lipschitz _ _ hq)

private theorem marginal (h : Normalized σ ν) (τ : Time) (p q : ℝ)
    (i : Fin 3) (hB : 1 ≤ B) {φ : ℝ → ℝ} (hφ : Jump.Test B φ) :
    Tendsto (fun R : ℝ => ∫ w, φ (gain τ (Jump.slope (-R) 0 R p q) (![-R,0,R] i) w)
      ∂(σ.prod ν : Measure Pair)) atTop
        (𝓝 (expectation σ ν τ (left p q i) (right p q i) φ)) := by
  let L := (max |p| |q|).toNNReal
  have hp : |p| ≤ L := (le_max_left _ _).trans (le_coe_toNNReal _)
  have hq : |q| ≤ L := (le_max_right _ _).trans (le_coe_toNNReal _)
  have hl : |left p q i| ≤ L := by fin_cases i <;> simp [left,hp,hq]
  have hr : |right p q i| ≤ L := by fin_cases i <;> simp [right,hp,hq]
  obtain ⟨C,r,_,_,hc⟩ := h.bounds (L+L) ⟨τ.val,τ.property.le⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun u : ℝ => 2*B*(C*exp (-u))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul C).const_mul (2*B)
  obtain ⟨u,hu,hv⟩ := ((eventually_ge_atTop 1).and (ht.eventually_lt_const hε)).exists
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (C*u^r*canonicalWidth τ)]
    with R hR hR'
  let y := ![-R,0,R] i
  let g := kink (left p q i) (right p q i) y
  rw [Real.dist_eq,← shift_kink h τ _ _ y hφ.measurable]
  refine lt_of_le_of_lt (Jump.Test.difference
    (hφ.comp (measurable_gain τ (Jump.slope (-R) 0 R p q) y))
    (hφ.comp (measurable_gain τ g y)) (zero_le_one.trans hB) (hc τ le_rfl y u hu) ?_) hv
  intro w hw
  have hy : |y-y| ≤ canonicalWidth τ := by simpa using (canonicalWidth_pos τ).le
  have h₁ := hw _ (slope_lipschitz hp hq R) y hy
  have h₂ := hw _ (kink_lip hl hr y) y hy
  have he (x : ℝ) (hx : |x-y| ≤ C*u^r*canonicalWidth τ) :
      Jump.slope (-R) 0 R p q x - Jump.slope (-R) 0 R p q y = g x - g y := by
    rw [slope_agrees hR p q i rfl (hx.trans hR'),show g y = 0 from kink_center _ _ _,sub_zero]
  exact congrArg φ (le_antisymm (gain_le h₁ h₂ he) (gain_le h₂ h₁ fun _ hx => (he _ hx).symm))

private theorem separated (hR : 2*x*canonicalWidth τ < R) (hx : 0 ≤ x) :
    Spatial.Separated τ x ![-R,0,R] ![-R,0,R] := by
  intro i j hij
  apply disjoint_left.mpr
  rintro z ⟨hl,hr⟩ ⟨hl',hr'⟩
  have hp := mul_nonneg hx (canonicalWidth_pos τ).le
  fin_cases i <;> fin_cases j <;> simp at hij hl hr hl' hr' <;> linarith

theorem factor (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν) (τ : Time) (p q : ℝ)
    (hB : 1 ≤ B) {φ : Tests} (hφ : ∀ i, Jump.Test B (φ i)) :
    Tendsto (fun R : ℝ => ∫ w, product τ (-R) 0 R p q φ w ∂(σ.prod ν : Measure Pair)) atTop
      (𝓝 (∏ i, expectation σ ν τ (left p q i) (right p q i) (φ i))) := by
  have hm := tendsto_finsetProd Finset.univ (fun i _ => marginal h τ p q i hB (hφ i))
  refine hm.congr_dist ?_
  let L := (max |p| |q|).toNNReal
  have hp : |p| ≤ L := (le_max_left _ _).trans (le_coe_toNNReal _)
  have hq : |q| ≤ L := (le_max_right _ _).trans (le_coe_toNNReal _)
  obtain ⟨C,r,hC,_,hc⟩ := mixing h.brownian hs (L+L) ⟨τ.val,τ.property.le⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun u : ℝ => Jump.cost B 3 * (C * 3 * (1+1) * exp (-u))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.const_mul (C * 3 * (1+1))).const_mul (Jump.cost B 3)
  obtain ⟨u,hu,hv⟩ := ((eventually_ge_atTop 1).and (ht.eventually_lt_const hε)).exists
  filter_upwards [eventually_gt_atTop (2*(C*u^r)*canonicalWidth τ)] with R hR
  have hx := mul_nonneg (zero_le_one.trans hC) (rpow_nonneg (zero_le_one.trans hu) r)
  have he := hc τ le_rfl u 1 (C*u^r) hu le_rfl le_rfl (Fin 3) ![-R,0,R] ![-R,0,R]
    (fun _ => le_rfl) (fun _ => le_add_of_nonneg_right (by simpa using (canonicalWidth_pos τ).le))
    (separated hR hx) (fun _ => Jump.slope (-R) 0 R p q) (fun _ => slope_lipschitz hp hq R)
    B hB (fun i x => φ i x.1) (fun i => (hφ i).comp measurable_fst)
  rw [Fintype.card_fin,Nat.cast_ofNat] at he
  rw [Real.dist_0_eq_abs,abs_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
  exact he.trans_lt hv

end
end KPZ.ThreeJump
