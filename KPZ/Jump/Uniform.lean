module

public import KPZ.Jump.Change
public import KPZ.Jump.Separate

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

def Nearby (τ : Time) (d y : ℝ) (w : Pair) : Prop :=
  ∀ g : Line, LipschitzWith 2 g → |gain τ g y w| ≤ 1 ∧
    (∃ x : ℝ, |x-y| ≤ d ∧ TiltLaw.candidate τ g y w x = gain τ g y w) ∧
    ∀ x : ℝ, TiltLaw.candidate τ g y w x ≤ gain τ g y w

theorem nearby_of_bound (hd : C*u^p*canonicalWidth τ ≤ d)
    (ha : C*u^p*canonicalHeight τ ≤ 1)
    (h : ∀ g : Line, LipschitzWith 2 g →
      Bound canonicalHeight canonicalWidth C p τ u (addDrift g w) y) : Nearby τ d y w := by
  intro g hg
  have hb := h g hg
  obtain ⟨⟨x,hx⟩,hw⟩ := TiltLaw.best hb.stable y
  refine ⟨hb.change.trans ha,⟨x,?_,hx⟩,fun z => hw (mem_range_self _)⟩
  exact (hb.optimizer (sub_left_inj.mp hx)).trans hd

def Apart {ι : Type} (d : ℝ) (a b : ι → ℝ) : Prop :=
  Pairwise fun i j => Disjoint (Icc (a i - d/4) (b i + d/4)) (Icc (a j - d/4) (b j + d/4))

structure Uniform (σ : LineLaw) (ν : FieldLaw) (τ : Time) (d δ K : ℝ) : Prop where
  normal : Normalized σ ν
  time : τ.val ≤ 1
  length : 0 < d
  short : d ≤ 1
  error : 0 < δ
  factor : 1 ≤ K
  nearby : ∀ y : ℝ, Except (σ.prod ν : Measure Pair) (δ^2) (Nearby τ d y)
  norm : ∀ y : ℝ, ∀ g : Line, LipschitzWith 2 g →
    NormBound (σ.prod ν : Measure Pair) (gain τ g y) 2 K
  product : ∀ M : ℝ, 1 ≤ M → ∀ (ι : Type) [Fintype ι] (a b : ι → ℝ),
    (∀ i, a i ≤ b i) → (∀ i, b i ≤ a i + M*canonicalWidth τ) → Apart d a b →
    ∀ g : ι → Line, (∀ i, LipschitzWith 2 (g i)) →
    ∀ B : ℝ, 1 ≤ B → ∀ φ : ι → Observation → ℝ, (∀ i, Test B (φ i)) →
    |(∫ w, ∏ i, φ i (observe τ (a i) (b i) (g i) w) ∂(σ.prod ν : Measure Pair)) -
      ∏ i, ∫ w, φ i (observe τ (a i) (b i) (g i) w) ∂(σ.prod ν : Measure Pair)| ≤
        cost B (Fintype.card ι)*Fintype.card ι*(M+1)*δ^2

theorem uniform (h : Normalized σ ν) (hs : Spatial.OutputBound σ ν) :
    ∃ C p K : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ 1 ≤ K ∧
      ∀ τ : Time, τ.val ≤ 1 → ∀ d u : ℝ, 0 < d → d ≤ 1 → 1 ≤ u →
        C*u^p*canonicalWidth τ ≤ d → C*u^p*canonicalHeight τ ≤ 1 →
        Uniform σ ν τ d (C*exp (-u/2)) K := by
  obtain ⟨C,p,hC,hp,hb⟩ := h.bounds 2 1
  obtain ⟨D,q,hD,hq,hm⟩ := mixing h.brownian hs 2 1
  obtain ⟨K,hK,hn⟩ := normalized_norms h.bounds 2 1 (q := 2) (by norm_num) (by norm_num)
  let L := max C (4*D)
  have hL := hC.trans (le_max_left C (4*D))
  refine ⟨L,max p q,K,hL,hp.trans (le_max_left _ _),hK,?_⟩
  intro τ ht d u hd hd' hu hw ha
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hv := zero_lt_one.trans_le hu
  have h₁ : C*u^p ≤ L*u^(max p q) := mul_le_mul (le_max_left _ _)
    (rpow_le_rpow_of_exponent_le hu (le_max_left _ _)) (by positivity) hl.le
  have hw' := canonicalWidth_pos τ
  have ha' := canonicalHeight_pos τ
  have h₀ : τ.val ≤ ((1:ℝ≥0):ℝ) := ht
  refine ⟨h,ht,hd,hd',by positivity,hK,fun y => ?_,fun y g hg => ?_,?_⟩
  · apply exp_error hL
    apply ((hb τ h₀ y u hu).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)).imp
    exact fun w hw₁ => nearby_of_bound ((mul_le_mul_of_nonneg_right h₁ hw'.le).trans hw)
      ((mul_le_mul_of_nonneg_right h₁ ha'.le).trans ha) (fun g hg => hw₁ g hg y (by simpa using hw'.le))
  · have hh : canonicalHeight τ ≤ 1 := Real.rpow_le_one (le_of_lt τ.property) ht (by norm_num)
    exact (hn τ h₀ y g hg).mono (mul_le_of_le_one_right (zero_le_one.trans hK) hh)
  intro M hM ι _ a b hab hm' hsep g hg B hB φ hφ
  let R := d/4/canonicalWidth τ
  have hR : D*u^q ≤ R := by
    have h₂ : (4*D)*u^q ≤ L*u^(max p q) := mul_le_mul (le_max_right _ _)
      (rpow_le_rpow_of_exponent_le hu (le_max_right _ _)) (by positivity) hl.le
    rw [show R = _ from rfl,le_div_iff₀ hw']
    linarith only [(mul_le_mul_of_nonneg_right h₂ hw'.le).trans hw]
  have hsep' : Separated τ R a b := by
    simpa only [Apart,Separated,enlarged,R,div_mul_cancel₀ _ hw'.ne'] using hsep
  refine (hm τ h₀ u M R hu hM hR _ a b hab hm' hsep' g hg B hB φ hφ).trans ?_
  have he : D*exp (-u) ≤ (L*exp (-u/2))^2 := by
    rw [mul_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ)*(-u/2) = -u by push_cast;ring]
    exact mul_le_mul_of_nonneg_right ((show D ≤ L by unfold L; exact le_max_of_le_right (by linarith)).trans (le_self_pow₀ hL (by decide))) (exp_pos _).le
  have hc := cost_pos (zero_lt_one.trans_le hB) (Fintype.card ι)
  have hM₀ := zero_le_one.trans hM
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  exact le_of_eq (by ring)

end
end KPZ.Jump
