module

public import KPZ.Response.LinearStep
public import KPZ.Response.GaussianStep

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

def squareError (V : ℝ≥0) (ℓ : ℕ) (s t : ℤ) (x : Heights) : ℝ :=
  (increment s t x)^2 - (V:ℝ)*ℓ

namespace PriceList

def value (L : PriceList) (P : Measure Heights) (V : ℝ≥0) (τ : ℝ) (s : ℤ) :=
  ∫ p, L.hybrid τ s p ∂P.prod (walkLaw V)

def quadraticTerm (L : PriceList) (P : Measure Heights) (V : ℝ≥0)
    (τ : ℝ) (ℓ : ℕ) (a b s t : ℤ) :=
  ∫ p, L.quadraticCoef τ a b p * squareError V ℓ s t p.1 ∂P.prod (walkLaw V)

variable {P : Measure Heights} [IsProbabilityMeasure P] {C ε τ u : ℝ} {V : ℝ≥0}
  {L : PriceList} {R ℓ : ℕ} {s t : ℤ}

theorem quadratic_integrable (L : PriceList) (hP : WalkBounds P C) (hτ : 0 < τ) (V : ℝ≥0)
    (hℓ : t = s+ℓ) (a b : ℤ) :
    Integrable (fun p => L.quadraticCoef τ a b p * squareError V ℓ s t p.1)
      (P.prod (walkLaw V)) :=
  (L.quadratic_norm hτ a b).finite.integrable_mul
    ((hP.fourth s t ℓ (by omega)).square_error.comp measurePreserving_fst).finite

private theorem integrated_taylor (h : L.Gap s t) (hP : WalkBounds P C)
    (hQ : WalkBounds (walkLaw V) C) (hτ : 0 < τ) (hℓ : t = s+ℓ) :
    |L.value P V τ t - L.value P V τ s -
      (∫ p, L.linearCoef τ s t p * increment s t p.1 ∂P.prod (walkLaw V)) -
      L.quadraticTerm P V τ ℓ s t s t / 2| ≤ 2 * (C*√(ℓ:ℝ))^3 / τ^2 := by
  let μ := P.prod (walkLaw V)
  let X := increment s t ∘ (Prod.fst : Heights × Heights → Heights)
  let Y := increment s t ∘ (Prod.snd : Heights × Heights → Heights)
  let U := fun p => L.linearCoef τ s t p * X p
  let Z := fun p => L.linearCoef τ s t p * Y p
  let A := fun p => L.quadraticCoef τ s t p * squareError V ℓ s t p.1
  let B := fun p => L.quadraticCoef τ s t p * squareError V ℓ s t p.2
  let E := fun p => L.hybrid τ t p - L.hybrid τ s p - U p + Z p - (A p - B p)/2
  have hst : s ≤ t := by omega
  have hX : NormBound μ X 4 (C*√(ℓ:ℝ)) :=
    (hP.fourth s t ℓ (by omega)).comp measurePreserving_fst
  have hY : NormBound μ Y 4 (C*√(ℓ:ℝ)) :=
    (hQ.fourth s t ℓ (by omega)).comp measurePreserving_snd
  have hU : Integrable U μ := (L.linear_norm τ s t).finite.integrable_mul
    (hX.down (by norm_num : (2:ENNReal) ≤ 4)).finite
  have hZ : Integrable Z μ := (L.linear_norm τ s t).finite.integrable_mul
    (hY.down (by norm_num : (2:ENNReal) ≤ 4)).finite
  have hA : Integrable A μ := L.quadratic_integrable hP hτ V hℓ s t
  have hB : Integrable B μ :=
    (L.quadratic_norm hτ s t).finite.integrable_mul (hY.square_error (V := V)).finite
  have hH (a : ℤ) : Integrable (L.hybrid τ a) μ :=
    L.integrable_hybrid hP.integrable hQ.integrable hτ a
  have hE : Integrable E μ := ((((hH t).sub (hH s)).sub hU).add hZ).sub
    ((hA.sub hB).div_const 2)
  have hi : (∫ p, E p ∂μ) = L.value P V τ t - L.value P V τ s -
      (∫ p, U p ∂μ) - L.quadraticTerm P V τ ℓ s t s t / 2 := by
    have hz : (∫ p, Z p ∂μ) = 0 := h.noise_linear hst V τ
    have hb : (∫ p, B p ∂μ) = 0 := h.noise_quadratic hℓ V τ
    have hh := integral_sub ((((hH t).sub (hH s)).sub hU).add hZ) ((hA.sub hB).div_const 2)
    rw [integral_add' (((hH t).sub (hH s)).sub hU) hZ,integral_sub' ((hH t).sub (hH s)) hU,
      integral_sub' (hH t) (hH s),integral_div,integral_sub' hA hB,hb,hz,sub_zero,add_zero] at hh
    exact hh
  change |L.value P V τ t - L.value P V τ s - (∫ p, U p ∂μ) -
    L.quadraticTerm P V τ ℓ s t s t / 2| ≤ _
  rw [← hi]
  have hm := (hX.cube.add hY.cube le_rfl).const_mul (by positivity : 0 ≤ 1/τ^2)
  have he : NormBound μ E 1 (1/τ^2 * ((C*√(ℓ:ℝ))^3 + (C*√(ℓ:ℝ))^3)) := by
    apply hm.mono_ae hE.aestronglyMeasurable
    filter_upwards with p
    have hh := h.taylor hst hτ p.1 p.2
    simp only [E,A,B,U,Z,X,Y,squareError,Function.comp_apply,increment,Pi.sub_apply,
      Pi.add_apply,abs_of_nonneg (by positivity :
      0 ≤ 1/τ^2 * (|walk t p.1 - walk s p.1|^3 + |walk t p.2 - walk s p.2|^3))]
    convert hh using 1
    · congr 1
      ring
    · ring
  exact (he.mean le_rfl).trans_eq (by ring)

private theorem freeze {a : ℤ} {D : ℕ} (h : L.Gap a (a+D)) (hP : WalkBounds P C)
    (hQ : WalkBounds (walkLaw V) C) (hτ : 0 < τ) (hℓ : t = s+ℓ) (ha : a ≤ s)
    (hb : t ≤ a+D) (hs : s < a+D) :
    |L.quadraticTerm P V τ ℓ s t s t - L.quadraticTerm P V τ ℓ a a s t| ≤
      1/τ^2 * (C*√(D:ℝ) + C*√(D:ℝ)) * ((C^2+V)*ℓ) := by
  let μ := P.prod (walkLaw V)
  let K := L.quadraticCoef τ s t - L.quadraticCoef τ a a
  have hX : NormBound μ (increment a s ∘ Prod.fst) 2 (C*√(D:ℝ)) :=
    (hP.increment (by omega)).comp measurePreserving_fst
  have hY : NormBound μ (increment a t ∘ Prod.snd) 2 (C*√(D:ℝ)) :=
    (hQ.increment (by omega)).comp measurePreserving_snd
  have hK : NormBound μ K 2 (1/τ^2 * (C*√(D:ℝ) + C*√(D:ℝ))) := by
    apply ((hX.sub hY (by norm_num)).abs.const_mul (by positivity : 0 ≤ 1/τ^2)).mono_ae
      ((L.quadraticCoef_measurable τ s t).sub
        (L.quadraticCoef_measurable τ a a)).aestronglyMeasurable
    filter_upwards with p
    exact (h.curvature_change ha hs hτ t p.1 p.2).trans
      ((by ring : _ / τ^2 = 1/τ^2 * |(walk s p.1 - walk a p.1) - (walk t p.2 - walk a p.2)|).le.trans
        (le_abs_self _))
  have he : NormBound μ (squareError V ℓ s t ∘ Prod.fst) 2 ((C^2+V)*ℓ) :=
    ((hP.fourth s t ℓ (by omega)).square_error (V := V)).comp measurePreserving_fst
  unfold quadraticTerm
  rw [← integral_sub (L.quadratic_integrable hP hτ V hℓ s t)
    (L.quadratic_integrable hP hτ V hℓ a a)]
  simp_rw [← sub_mul]
  exact (hK.mul he).mean le_rfl

def stepError (V : ℝ≥0) (C ε τ u : ℝ) (ℓ D : ℕ) : ℝ :=
  2*ε/u + u/τ * (C*√(ℓ:ℝ)) + 2*(C*√(ℓ:ℝ))^3/τ^2 +
    C*√(D:ℝ) * ((C^2+V)*ℓ) / τ^2

theorem Gap.step_estimate {a : ℤ} {D : ℕ} (h : L.Gap a (a+D))
    (hw : L.InWindow R) (hP : WalkBounds P C) (hQ : WalkBounds (walkLaw V) C)
    (hm : MixedAt P R ε) (hτ : 0 < τ) (hu : 0 < u)
    (hs : s ∈ window 0 R) (ht : t ∈ window 0 R) (hℓ : t = s+ℓ)
    (ha : a ≤ s) (hb : t ≤ a+D) (hs' : s < a+D) :
    |L.value P V τ t - L.value P V τ s - L.quadraticTerm P V τ ℓ a a s t / 2| ≤
      stepError V C ε τ u ℓ D := by
  have hl := hw.linear (Q := walkLaw V) hP hm hs ht hℓ hτ hu
  have hi := integrated_taylor (h.subgap ha hb) hP hQ hτ hℓ
  have hf := freeze h hP hQ hτ hℓ ha hb hs'
  rw [show 1/τ^2 * (C*√(D:ℝ) + C*√(D:ℝ)) * ((C^2+V)*ℓ) =
    2 * (C*√(D:ℝ) * ((C^2+V)*ℓ)/τ^2) by ring] at hf
  rw [abs_le] at hl hi hf ⊢
  unfold stepError
  constructor <;> linarith

end PriceList

end Response

end
end KPZ
