module

public import KPZ.ReferenceCompact.Read
public import KPZ.Geodesics.Planar

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}
variable {ι : Type*} {ℓ : Filter ι} {N : ι → ℕ} {Z : ι → Environment}
  {qx : R4up} {V : ι → Vertex} {t₀ t₁ t₂ : ℝ}

variable {γ : ProbabilityMeasure Draw}

theorem Joint.ae (h : Joint κ Q γ) {P : Passage → Prop}
    (hp : ∀ᵐ w ∂(γ : Measure Draw), P w.2) : ∀ᵐ F ∂(Q : Measure Passage), P F := by
  have : StandardBorelSpace Environment := inferInstance
  let ρ := (γ : Measure Draw).map Prod.swap
  obtain ⟨g,hg⟩ := Response.Transport.realization ρ
  have he : ρ.fst = (Q : Measure Passage) :=
    (Measure.fst_map_prodMk measurable_snd measurable_fst).trans h.landscape.map_eq
  rw [he] at hg
  have hr : MeasurePreserving Prod.swap ρ γ := by
    refine ⟨measurable_swap,?_⟩
    unfold ρ
    rw [Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  have ht : ∀ᵐ w ∂(Q : Measure Passage).prod (volume : Measure unitInterval), P w.1 :=
    (hr.comp hg).quasiMeasurePreserving.ae hp
  filter_upwards [Measure.ae_ae_of_ae_prod ht] with F hF
  exact hF.exists.choose_spec

theorem Joint.supported (h : Joint κ Q γ) :
    ∀ᵐ F ∂(Q : Measure Passage), ∃ Z : ℕ → Environment, Approaches atTop κ Z F := by
  apply h.ae
  filter_upwards [h.limit] with w hw
  exact ⟨fun j => w.1 (κ j),h.diverges,hw⟩

theorem hold (ht : t₀ < t₁) (x y : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ K,
      Valid K n (coord n t₀) (coord n t₁) (site x n) (site y n) := by
  filter_upwards [valid_eventually ⟨(x,t₀,y,t₁),ht⟩] with n hn
  obtain ⟨K,hK⟩ := hn
  exact ⟨K,hK.valid⟩

theorem sites_order (n : ℕ) (h : x ≤ y) : site x n ≤ site y n :=
  Int.floor_mono (mul_le_mul_of_nonneg_right h (by positivity))

theorem read_arc (h : Approaches ℓ N Z F) (ht : t₀ < t₁) (x y : ℝ) :
    Tendsto (fun t => arc (coord (N t) t₀) (coord (N t) t₁)
      (site x (N t)) (site y (N t)) (Z t)/(2*(N t:ℝ))) ℓ
      (𝓝 (fieldAt F t₀ t₁ ht x y)) :=
  h.read ⟨(x,t₀,y,t₁),ht⟩

theorem Approaches.monge [ℓ.NeBot] (h : Approaches ℓ N Z F) : Geodesics.Monge F := by
  intro s t hs x x' y y' hx hy
  apply le_of_tendsto_of_tendsto ((read_arc h hs x y').add (read_arc h hs x' y))
    ((read_arc h hs x y).add (read_arc h hs x' y'))
  filter_upwards [h.scales.eventually (hold hs x y'),h.scales.eventually (hold hs x' y)]
    with n hn hn'
  obtain ⟨_,ha⟩ := hn
  obtain ⟨_,hb⟩ := hn'
  simp only [arc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact ReferenceSpatial.monge _ (add_le_add_left (sites_order _ hx) _)
    hb.feasible.2.1 (add_le_add_left (sites_order _ hy) _) ha.feasible.2.2

theorem delay_advance (h : a₀ ≤ a₁) (z : Environment) :
    delay (span a₀ a₁) (advance (2*a₀) z) = advance (2*a₁) z := by
  funext t
  unfold delay advance
  rw [span_cast h,show 2*a₀+(2*(a₁-a₀)+t) = 2*a₁+t by ring]

theorem arc_split (z : Environment) (hi : Valid K X a₀ a₁ i j)
    (hj : Valid C X a₁ b₀ j k) :
    arc a₀ a₁ i j z + arc a₁ b₀ j k z ≤ arc a₀ b₀ i k z := by
  obtain ⟨ha,h₁,h₂⟩ := hi.feasible
  obtain ⟨hb,h₃,h₄⟩ := hj.feasible
  have he := point_split_lower (advance (2*a₀) z) h₁ h₂ h₃ h₄
  rwa [delay_advance ha.le,← span_add ha.le hb.le] at he

theorem Approaches.super [ℓ.NeBot] (h : Approaches ℓ N Z F) :
    Geodesics.Superadditive F := by
  intro s u t hs ht x z y
  apply le_of_tendsto_of_tendsto ((read_arc h hs x z).add (read_arc h ht z y))
    (read_arc h (hs.trans ht) x y)
  filter_upwards [h.scales.eventually (hold hs x z),h.scales.eventually (hold ht z y)]
    with n hn hn'
  obtain ⟨_,ha⟩ := hn
  obtain ⟨_,hb⟩ := hn'
  rw [← add_div]
  exact div_le_div_of_nonneg_right (arc_split _ ha hb) (by positivity)

theorem Joint.monge (h : Joint κ Q γ) : ∀ᵐ F ∂(Q : Measure Passage), Geodesics.Monge F :=
  h.supported.mono fun _ ⟨_,hh⟩ => hh.monge

theorem Joint.super (h : Joint κ Q γ) :
    ∀ᵐ F ∂(Q : Measure Passage), Geodesics.Superadditive F :=
  h.supported.mono fun _ ⟨_,hh⟩ => hh.super

end
end KPZ.ReferenceCompact
