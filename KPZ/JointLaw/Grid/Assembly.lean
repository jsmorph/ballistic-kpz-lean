module

public import KPZ.JointLaw.Grid.Bracket

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

open KPZDirectedLandscape Intrinsic Geodesics Comparison.Endpoint

variable {x y h c D B Δ : ℝ} {f g F H K U V : Line}

variable {P Q : FieldLaw} {τ θ : Time}

structure Works (u h d a t : ℝ) (n : ℕ) : Prop where
  large : 1 ≤ u
  step : 0 < h
  span : 40*u*h^2 ≤ 1/2
  horizon : 0 < t
  short : t ≤ 1/2
  drift : 0 ≤ d
  shift : d*√t*u ≤ 1
  barrier : 0 < a
  budget : u*h+2*(2*(√(40*u*h^2)*u))+d*(40*u*h^2) ≤ a
  scales : Right.clock a 2 n ≤ t

def totalError (u h a t : ℝ) (n : ℕ) :=
  u*exp (-u)+u*exp (-u)+(Jump.count u (h^2):ℝ)*centerError a t u n

def join (w : (Pair × Passage) × Line × Line) : Horizon.Source × Pair :=
  (((w.1.1.1,w.2.1),w.1.1.2),(w.2.2,w.1.2))

theorem join_law (σ : LineLaw) (Q P : FieldLaw) :
    MeasurePreserving join (((σ.prod Q).prod P).prod (σ.prod σ) : Measure ((Pair × Passage) × Line × Line))
      (((σ.prod σ).prod Q).prod (σ.prod P)) :=
  ((Flat.flip_last (σ : Measure Line) (Q : Measure Passage) (σ : Measure Line)).prod
    Measure.measurePreserving_swap).comp
      (exchange_products (σ.prod Q : Measure Pair) (P : Measure Passage)
        (σ : Measure Line) (σ : Measure Line))

theorem lift_pair {E : Pair × Passage → Prop}
    (h : Except (((σ.prod σ).prod Q).prod (σ.prod P) : Measure (Horizon.Source × Pair)) c
      (fun w => E ((w.1.1.1,w.1.2),w.2.2))) :
    Except ((σ.prod Q).prod P : Measure (Pair × Passage)) c E := by
  have hm := h.pull (join_law σ Q P)
  let A := {w | ¬ E w}
  change (((σ.prod Q).prod P : Measure (Pair × Passage)).prod
    (σ.prod σ : Measure (Line × Line))).real (Prod.fst ⁻¹' A) ≤ c at hm
  rw [← Set.prod_univ,measureReal_def,Measure.prod_prod,measure_univ,mul_one] at hm
  exact hm

theorem assembled (hq : Normalized σ Q) (hp : Normalized σ P) (hs : Flat.Growth σ)
    (hQ : Reference.Approximation Q) (hw : Works u h d a t n)
    (hp' : |p| ≤ u) (hD : u < D) (hD' : D+u ≤ d) (hB : B+u ≤ d)
    (ho : Except ((σ.prod σ).prod Q : Measure Horizon.Source) (u*exp (-u))
      (Ordered τ u p q D))
    (hc : Except (σ.prod P : Measure Pair) (u*exp (-u)) (Confined θ u y B)) :
    Except ((σ.prod Q).prod P : Measure (Pair × Passage)) (totalError u h a t n)
      (LocalAgreement τ θ p q y u h) := by
  have hu := hw.large
  have hh := hw.step
  have hΔ : 0 < 40*u*h^2 := by positivity
  have hb : 2*(2*(√(40*u*h^2)*u)) ≤ a := by
    linarith only [hw.budget,mul_nonneg (show 0 ≤ u by linarith) hh.le,
      mul_nonneg hw.drift hΔ.le]
  have hd : D-p ≤ d := by linarith [(abs_le.mp hp').1]
  have hr (i : ℕ) := center hq hs hQ ((abs_le.mp hp').2.trans_lt hD) hΔ hd hw.barrier
    hw.horizon hu hb hw.shift hw.scales (backLine_law hp θ B) (backLine_law hp θ (-B))
    τ (centerAt u h i)
  let μ := (((σ.prod σ).prod Q).prod (σ.prod P) : Measure (Horizon.Source × Pair))
  have hi := Drift.all_except (S := Finset.range (Jump.count u (h^2)))
    (fun i _ => hr i)
  rw [Finset.card_range] at hi
  have h₁ : MeasurePreserving Prod.fst μ ((σ.prod σ).prod Q) := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd μ (σ.prod P) := measurePreserving_snd
  apply lift_pair
  apply (((ho.pull h₁).and (hc.pull h₂)).and hi).imp
  intro w hm z hz hmax x₁ x₂ hx₁ hx₂
  exact grid_agreement hu hh hw.span hw.short (by linarith only [hp',hB] : |p|+B ≤ d)
    hw.drift hw.budget hm.1.2 hm.1.1.1 hm.1.1.2 hm.2 hz hmax hx₁ hx₂

end
end KPZ.JointLaw.Branch
