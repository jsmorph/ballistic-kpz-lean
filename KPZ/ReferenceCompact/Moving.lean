module

public import KPZ.ReferenceCompact.Bounds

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
variable {s' t' a' b' : ι → ℝ}
  {G : ι → ℝ → ℝ} {U : Ultrafilter ι}

theorem field_limit (F : Passage) (ht : s₁ < s₂) (ht' : ∀ i, s' i < t' i)
    (hs : Tendsto s' ℓ (𝓝 s₁)) (he : Tendsto t' ℓ (𝓝 s₂))
    (ha : Tendsto a' ℓ (𝓝 x)) (hb : Tendsto b' ℓ (𝓝 y)) :
    Tendsto (fun i => fieldAt F (s' i) (t' i) (ht' i) (a' i) (b' i)) ℓ
      (𝓝 (fieldAt F s₁ s₂ ht x y)) := by
  have hh : Tendsto (fun i => (⟨(a' i,s' i,b' i,t' i),ht' i⟩ : R4up)) ℓ
      (𝓝 ⟨(x,s₁,y,s₂),ht⟩) :=
    tendsto_subtype_rng.mpr (ha.prodMk_nhds (hs.prodMk_nhds (hb.prodMk_nhds he)))
  exact (F.continuous.tendsto _).comp hh

theorem fits_eventually (F : Passage) (ht : s₁ < s₂) (ht' : ∀ i, s' i < t' i)
    (hs : Tendsto s' ℓ (𝓝 s₁)) (he : Tendsto t' ℓ (𝓝 s₂))
    (ha : Tendsto a' ℓ (𝓝 x)) (hb : Tendsto b' ℓ (𝓝 y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in ℓ, Fits F (s' i) (t' i) (a' i) (b' i) K := by
  let f i := fieldAt F (s' i) (t' i) (ht' i) (a' i) (b' i)
  have hl := (((hs.abs.add he.abs).add ha.abs).add hb.abs).add
    (field_limit F ht ht' hs he ha hb).abs
  refine ⟨|s₁|+|s₂|+|x|+|y|+|fieldAt F s₁ s₂ ht x y|+1,by positivity,?_⟩
  filter_upwards [hl.eventually (gt_mem_nhds (lt_add_one _))] with i hi
  refine ⟨ht' i,?_,?_,?_,?_,?_⟩ <;>
    linarith only [hi,abs_nonneg (s' i),abs_nonneg (t' i),abs_nonneg (a' i),abs_nonneg (b' i),
      abs_nonneg (f i),neg_le_abs (s' i),le_abs_self (t' i),neg_le_abs (f i)]

def stretch (s t a b u : ℝ) := a + (u-s)*((b-a)/(t-s))

theorem stretch_left (s t a b : ℝ) : stretch s t a b s = a := by simp [stretch]

theorem stretch_right (ht : s₁ < s₂) (a b : ℝ) : stretch s₁ s₂ a b s₂ = b := by
  have hp := sub_pos.mpr ht
  unfold stretch
  field_simp
  ring

theorem stretch_mono (ht : s₁ < s₂) (ha : a < b) : StrictMono (stretch s₁ s₂ a b) := by
  intro u v huv
  unfold stretch
  gcongr

theorem stretch_limit (ht : s₁ < s₂) (hs : Tendsto s' ℓ (𝓝 s₁))
    (he : Tendsto t' ℓ (𝓝 s₂)) (u : ℝ) :
    Tendsto (fun i => stretch s₁ s₂ (s' i) (t' i) u) ℓ (𝓝 u) := by
  have hh := hs.add (((he.sub hs).div_const (s₂-s₁)).const_mul (u-s₁))
  rwa [div_self (sub_pos.mpr ht).ne',mul_one,add_sub_cancel] at hh

end
end KPZ.ReferenceCompact
