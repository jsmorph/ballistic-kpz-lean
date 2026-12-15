module

public import KPZ.Jump.Moments

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

theorem stable_ae (h : Normalized σ ν) (τ : Time) :
    ∀ᵐ w ∂(σ.prod ν : Measure Pair), localized τ w := by
  let T : ℝ≥0 := ⟨τ.val,le_of_lt τ.property⟩
  obtain ⟨C,p,_,_,hb⟩ := h.bounds 2 T
  have hu : Tendsto (fun u : ℝ => C*exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
  have he : Except (σ.prod ν : Measure Pair) 0 (localized τ) := by
    apply ge_of_tendsto hu
    filter_upwards [eventually_ge_atTop 1] with u h₁
    apply (hb τ le_rfl 0 u h₁).imp
    intro w hw
    simpa [addDrift] using (hw 0 zero_lip 0 (by simpa using (canonicalWidth_pos τ).le)).stable
  rw [ae_iff,← measureReal_eq_zero_iff]
  exact le_antisymm he measureReal_nonneg

theorem window (hp : Monge w.2) (hl : localized τ w)
    (ha : a ≤ b-d) (hr : c+d ≤ r) (h₁ : Nearby τ d b w) (h₂ : Nearby τ d c w)
    (hy : y ∈ Icc b c) :
    Profiles.evolve τ w y = localOutput τ a r w y := by
  obtain ⟨u,hu,he⟩ := (h₁ 0 zero_lip).2.1
  obtain ⟨v,hv,hf⟩ := (h₂ 0 zero_lip).2.1
  have h₃ : offer τ w b u = Profiles.evolve τ w b := by
    simpa [TiltLaw.candidate,gain,addDrift] using he
  have h₄ : offer τ w c v = Profiles.evolve τ w c := by
    simpa [TiltLaw.candidate,gain,addDrift] using hf
  have hu' : u ∈ Icc a r := by
    constructor <;> linarith only [ha,hr,(abs_le.mp hu).1,(abs_le.mp hu).2,hy.1,hy.2]
  have hv' : v ∈ Icc a r := by
    constructor <;> linarith only [ha,hr,(abs_le.mp hv).1,(abs_le.mp hv).2,hy.1,hy.2]
  have hg := achieved τ (hu'.1.trans hu'.2) w y
  refine le_antisymm ?_ ((hl.maximizes y).2 (image_subset_range _ _ hg.1))
  obtain ⟨x,hx⟩ := (hl.maximizes y).1
  rw [← hx]
  rcases le_total x a with hx|hx
  · apply le_trans _ (hg.2 ⟨u,hu',rfl⟩)
    have he' := (hl.maximizes b).2 (mem_range_self (f := offer τ w b) x)
    unfold offer at h₃ he' ⊢
    linarith only [h₃,he',hp 0 τ.val τ.property x u b y (hx.trans hu'.1) hy.1]
  rcases le_total x r with hx'|hx'
  · exact hg.2 ⟨x,⟨hx,hx'⟩,rfl⟩
  apply le_trans _ (hg.2 ⟨v,hv',rfl⟩)
  have hf' := (hl.maximizes c).2 (mem_range_self (f := offer τ w c) x)
  unfold offer at h₄ hf' ⊢
  linarith only [h₄,hf',hp 0 τ.val τ.property v x y c (hv'.2.trans hx') hy.2]

theorem Uniform.window (h : Uniform σ ν τ d δ K) (hab : b-a = d)
    (c : ℝ) :
    Except (σ.prod ν : Measure Pair) (2*δ^2) (fun w =>
      bridge τ a b w = Profiles.evolve τ w b - w.1 a ∧
      ∀ y ∈ Icc b c, Profiles.evolve τ w y = localOutput τ a (c+d) w y) := by
  rw [two_mul]
  apply ((h.nearby b).and (h.nearby c)).eventually
  have hs : MeasurePreserving Prod.snd (σ.prod ν : Measure Pair) ν := measurePreserving_snd
  filter_upwards [stable_ae h.normal τ,hs.quasiMeasurePreserving.ae h.normal.field.geometry] with w hw hp h₀
  refine ⟨?_,fun _ hy => Jump.window hp.planar hw (by linarith only [hab]) le_rfl h₀.1 h₀.2 hy⟩
  rw [bridge,clip_eq (h₀.1 0 zero_lip).1]
  simp only [gain,Drift.gap,addDrift,ContinuousMap.zero_apply,add_zero,Prod.mk.eta]
  ring

end
end KPZ.Jump
