module

public import KPZ.TiltLaw.Expected

@[expose] public section

namespace KPZ.TiltLaw

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open Drift Equilibrium KPZDirectedLandscape
open scoped Intrinsic
variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T V : ℝ≥0} {w : Pair}
  {n m j : ℕ}

theorem on_compacts {G : ℕ → Line} (f : Line)
    (h : ∀ N : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ N → G n x = f x) :
    Tendsto G atTop (𝓝 f) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro S hS
  obtain ⟨B,hB⟩ := hS.isBounded.exists_norm_le
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [h ⌈B⌉₊] with n hn x hx
  have he : |x| ≤ (⌈B⌉₊:ℝ) := (Real.norm_eq_abs x).symm.le.trans
    ((hB x hx).trans (Nat.le_ceil B))
  simpa only [hn x he,dist_self] using hε

theorem ramp_limit (p : ℝ) : Tendsto (fun n => ramp n p) atTop (𝓝 (linearDrift p)) := by
  apply on_compacts
  intro N
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N] with n hn hN x hx
  exact ramp_inside hn (hx.trans (by exact_mod_cast hN)) _

def cone (p : ℝ) : Line := ⟨fun x => |p| * |x|,by fun_prop⟩

private theorem maximum_on (hg : localized τ (addDrift g w)) (hg₀ : g 0 = 0)
    (hu : ∀ x, g x ≤ cone p x)
    (hm : ∀ x, (m:ℝ) ≤ |x| → offer τ (addDrift (cone p) w) y x ≤
      offer τ (addDrift (cone p) w) y 0) :
    IsGreatest (offer τ (addDrift g w) y '' Set.Icc (-(m:ℝ)) m)
      (Profiles.evolve τ (addDrift g w) y) := by
  obtain ⟨⟨x,hx⟩,ht⟩ := hg.maximizes y
  refine ⟨?_,fun z hz => ht (Set.image_subset_range _ _ hz)⟩
  rcases le_total |x| (m:ℝ) with h|h
  · exact ⟨x,abs_le.mp h,hx⟩
  refine ⟨0,by simp,le_antisymm (ht (Set.mem_range_self 0)) ?_⟩
  rw [← hx]
  apply le_trans _ ((hm x h).trans_eq ?_)
  · simp only [offer,addDrift,ContinuousMap.add_apply]
    gcongr
    exact hu _
  simp [offer,addDrift,cone,hg₀]

theorem evolve_limit (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (τ : Time) (p : ℝ) :
    ∀ᵐ w ∂(σ.prod ν : Measure Pair),
      Tendsto (fun n => Profiles.evolve τ (addDrift (ramp n p) w)) atTop
        (𝓝 (Profiles.evolve τ (addDrift (linearDrift p) w))) := by
  obtain ⟨η,hη,h⟩ := hl.coercivity
  have ho := Drift.optimized hρ hl
  rw [ProbabilityMeasure.toMeasure_prod] at ho ⊢
  filter_upwards [ho,Measure.quasiMeasurePreserving_fst.ae (sublinear hρ hl),
    Measure.quasiMeasurePreserving_snd.ae (hl.field.reversal.quasiMeasurePreserving.ae h)]
    with w hw hs hf
  obtain ⟨B,_,hB⟩ := hs 1 zero_lt_one
  have he (x : ℝ) : (addDrift (cone p) w).1 x ≤ B + (1+|p|)*|x| := by
    change w.1 x + |p| * |x| ≤ _
    linarith only [(le_abs_self _).trans (hB x)]
  apply on_compacts
  intro N
  obtain ⟨m,hm⟩ := cutoff τ (w := addDrift (cone p) w) hf hη (by positivity) he N
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop m] with n hn hmn y hy
  have hg := ramp_lip hn (Real.le_coe_toNNReal |p|)
  have hd := linearDrift_lipschitz (Real.le_coe_toNNReal |p|)
  have h₀ : ramp n p 0 = 0 := by simp [ramp_apply]
  have hu (x : ℝ) : ramp n p x ≤ cone p x := by
    have hc := hg.dist_le_mul x 0
    rw [Real.dist_eq,Real.dist_eq,h₀,sub_zero,sub_zero,Real.coe_toNNReal _ (abs_nonneg _)] at hc
    exact (le_abs_self _).trans hc
  have hu' (x : ℝ) : linearDrift p x ≤ cone p x :=
    (le_abs_self (p*x)).trans_eq (abs_mul _ _)
  have hd' := maximum_on (hw τ _ hd) (by simp) hu' (fun x hx => hm x y hx hy)
  apply (maximum_on (hw τ _ hg) h₀ hu (fun x hx => hm x y hx hy)).unique
  have hc : Set.EqOn (offer τ (addDrift (ramp n p) w) y)
      (offer τ (addDrift (linearDrift p) w) y) (Set.Icc (-(m:ℝ)) m) := by
    intro x hx
    have hx' := (abs_le.mpr hx).trans (show (m:ℝ) ≤ n by exact_mod_cast hmn)
    simp [offer,addDrift,ramp_inside hn hx']
  rw [hc.image_eq]
  exact hd'

end
end KPZ.TiltLaw
