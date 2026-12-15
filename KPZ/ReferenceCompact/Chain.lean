module

public import KPZ.ReferenceCompact.Corridor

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
open Geodesics
open Profiles (Time)
open Drift (canonicalWidth canonicalWidth_pos)
variable {τ : Time} {f : Track} {g : ℝ → ℝ} {s₁ s₂ : ℝ}

structure Chain (F : Passage) (s t x y : ℝ) (g : ℝ → ℝ) : Prop where
  forward : s < t
  start : g s = x
  finish : g t = y
  chain : ∀ a b c : ℝ, s ≤ a → ∀ hab : a < b, ∀ hbc : b < c, c ≤ t →
    fieldAt F a c (hab.trans hbc) (g a) (g c) =
      fieldAt F a b hab (g a) (g b) + fieldAt F b c hbc (g b) (g c)

theorem Chain.cut (h : Chain F s₁ s₂ x y g) (ha : s₁ < a) (hb : a < s₂) :
    fieldAt F s₁ s₂ h.forward x y =
      fieldAt F s₁ a ha x (g a) + fieldAt F a s₂ hb (g a) y := by
  simpa only [h.start,h.finish] using h.chain _ _ _ le_rfl ha hb le_rfl

theorem Chain.shift (h : Chain (shiftField 0 s₁ F) 0 (s₂-s₁) x y g) :
    Chain F s₁ s₂ x y (fun u => g (u-s₁)) := by
  refine ⟨sub_pos.mp h.forward,by simpa only [sub_self] using h.start,h.finish,?_⟩
  intro a b c ha hb hc hd
  have he := h.chain (a-s₁) (b-s₁) (c-s₁) (sub_nonneg.mpr ha)
    (sub_lt_sub_right hb s₁) (sub_lt_sub_right hc s₁) (sub_le_sub_right hd s₁)
  simpa only [shiftField,fieldAt,ContinuousMap.comp_apply,ContinuousMap.coe_mk,add_zero,
    sub_add_cancel] using he

theorem compact_trace (v : Ultrafilter ι) (P : ℝ → ι → ℝ)
    (h : ∀ u ∈ Icc s₁ s₂, ∃ R : ℝ, ∀ᶠ i in (v : Filter ι), |P u i| ≤ R) :
    ∃ g : ℝ → ℝ, ∀ u ∈ Icc s₁ s₂, Tendsto (P u) (v : Filter ι) (𝓝 (g u)) := by
  have hex (u : ℝ) : ∃ z : ℝ, u ∈ Icc s₁ s₂ → Tendsto (P u) (v : Filter ι) (𝓝 z) := by
    by_cases hu : u ∈ Icc s₁ s₂
    · obtain ⟨R,hr⟩ := h u hu
      have hh : ((v.map (P u) : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc (-R) R) := by
        rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
        filter_upwards [hr] with i hi
        exact abs_le.mp hi
      obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds _ hh
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (hu h).elim⟩
  choose g hg using hex
  exact ⟨g,hg⟩

theorem Approaches.chain {v : Ultrafilter ι} (h : Approaches (v : Filter ι) N Z F)
    {f : ι → Track} (hf : ∀ i, Tracked τ x y R (N i) (Z i) (f i)) :
    ∃ g, Chain F 0 τ.val x y g := by
  let J (u : ℝ) (i : ι) := vertexAt (f i) (coord (N i) u)
  let P (u : ℝ) (i : ι) := (J u i:ℝ)/(N i:ℝ)^2
  have hb (u : ℝ) (hu : u ∈ Icc 0 τ.val) (i : ι) : |P u i| ≤ R := by
    apply (hf i).bounded
    · simpa only [coord_zero] using coord_mono (N i) hu.1
    simpa only [coord_half _ τ.property.le] using coord_mono (N i) hu.2
  obtain ⟨g,hg⟩ := compact_trace v P (fun u hu => ⟨R,Eventually.of_forall (hb u hu)⟩)
  have ht := τ.property
  refine ⟨g,ht,?_,?_,?_⟩
  · apply tendsto_nhds_unique (hg 0 ⟨le_rfl,ht.le⟩)
    apply ((site_limit x).comp h.scales).congr
    exact fun i => by
      simp only [Function.comp_apply,P,J,coord_zero,vertexAt,Int.toNat_zero,mul_zero,
        (hf i).optimal.initial,sub_zero]
  · apply tendsto_nhds_unique (hg _ ⟨ht.le,le_rfl⟩)
    apply ((site_limit y).comp h.scales).congr
    exact fun i => by
      simp only [Function.comp_apply,P,J,coord_half _ ht.le,vertexAt,Int.toNat_natCast,
        (hf i).optimal.terminal,add_sub_cancel_left]
  intro a b c ha hab hbc hc
  have h₁ := hg a ⟨ha,(hab.trans hbc).le.trans hc⟩
  have h₂ := hg b ⟨ha.trans hab.le,hbc.le.trans hc⟩
  have h₃ := hg c ⟨ha.trans (hab.trans hbc).le,hc⟩
  unfold P at h₁ h₂ h₃
  apply tendsto_nhds_unique (h.score (hab.trans hbc) h₁ h₃)
  apply ((h.score hab h₁ h₂).add (h.score hbc h₂ h₃)).congr
  exact fun i => by
    simp only [J,segment (hf i).optimal ha hab.le hbc.le hc,add_div]

end
end KPZ.ReferenceCompact
