module

public import KPZ.ObservedPaths.Finite

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

variable {J : Prices} {W : Itinerary n} {R : Sequence n}
  {P : (Fin (n+1) → ℤ) → ℕ → Prop}

theorem retained (h : Chosen J x W R) (g : Avoids B P x W R) :
    Possible B P (missed (site x W) W R) := by
  obtain ⟨y,U,hu,hp,ha⟩ := g
  exact ⟨y,U,fun i => avoiding (h.1 i) (hu i) (fun h' =>
    ha (meet_joined h.1 hu i h')),hp⟩

theorem fixed (J : Prices) (B : Box) (τ : Fin n → ℝ≥0) (x : ℤ) (W : Itinerary n)
    (hP : ∀ z, Monotone (P z)) :
    panelLaw B τ {R | Chosen J x W R ∧ Avoids B P x W R} ≤
    panelLaw B τ {R | Possible B P R} * panelLaw B τ {R | Chosen J x W R} := by
  have hh := panels B τ (recorded J x W) (grows B hP)
  rw [lintegral_indicator_one (Set.to_countable _).measurableSet,
    lintegral_indicator_one (Set.to_countable _).measurableSet] at hh
  refine le_trans ?_ hh
  rw [← lintegral_indicator_one (Set.to_countable _).measurableSet]
  apply lintegral_mono
  apply Set.indicator_le
  rintro R ⟨hr,ha⟩
  simp [hr,retained hr ha]

def Known (J : Prices) (A : ℤ → Itinerary n → Prop) (R : Sequence n) :=
  ∃ x W, Chosen J x W R ∧ A x W

def Joint (J : Prices) (B : Box) (A : ℤ → Itinerary n → Prop)
    (P : (Fin (n+1) → ℤ) → ℕ → Prop) (R : Sequence n) :=
  ∃ x W, Chosen J x W R ∧ A x W ∧ Avoids B P x W R

theorem finite (J : Prices) (B : Box) (τ : Fin n → ℝ≥0)
    (A : ℤ → Itinerary n → Prop) (hP : ∀ z, Monotone (P z)) :
    panelLaw B τ {R | Joint J B A P R} ≤
      panelLaw B τ {R | Possible B P R} * panelLaw B τ {R | Known J A R} := by
  let U := {p : ℤ × Itinerary n // A p.1 p.2}
  let f (u : U) := {R | Chosen J u.val.1 u.val.2 R}
  let g (u : U) := {R | Chosen J u.val.1 u.val.2 R ∧ Avoids B P u.val.1 u.val.2 R}
  have h₁ : {R | Joint J B A P R} ⊆ ⋃ u, g u := by
    rintro R ⟨x,W,hc,ha,hg⟩
    exact Set.mem_iUnion.mpr ⟨⟨(x,W),ha⟩,hc,hg⟩
  have h₂ : (⋃ u, f u) ⊆ {R | Known J A R} := by
    intro R hr
    obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hr
    exact ⟨_,_,hu,u.property⟩
  have hd : Pairwise (Function.onFun Disjoint f) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun R hh hg => hab (Subtype.ext ?_)
    obtain ⟨hx,hw⟩ := Chosen.unique hh hg
    exact Prod.ext hx hw
  apply (measure_mono h₁).trans
  apply (measure_iUnion_le g).trans
  apply le_trans _ (mul_le_mul_right (measure_mono h₂) _)
  rw [measure_iUnion hd (fun _ => (Set.to_countable _).measurableSet),← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun u => fixed J B τ _ _ hP

end
end KPZ.ObservedPaths
