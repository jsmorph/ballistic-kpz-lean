module

public import KPZ.ReferenceCompact.Moving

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

theorem chain_limit (hb : Bounds F) (ht : s₁ < s₂)
    (hs : Tendsto s' (U : Filter ι) (𝓝 s₁)) (he : Tendsto t' (U : Filter ι) (𝓝 s₂))
    (ha : Tendsto a' (U : Filter ι) (𝓝 x)) (hd : Tendsto b' (U : Filter ι) (𝓝 y))
    (hc : ∀ i, Chain F (s' i) (t' i) (a' i) (b' i) (G i)) :
    ∃ g, Chain F s₁ s₂ x y g := by
  have ht' i := (hc i).forward
  obtain ⟨K,hK,hk⟩ := fits_eventually F ht ht' hs he ha hd
  obtain ⟨M,c,hb'⟩ := hb K hK
  let T i := stretch s₁ s₂ (s' i) (t' i)
  let P u i := G i (T i u)
  have hm (i : ι) : StrictMono (T i) := stretch_mono ht (ht' i)
  have hl i : T i s₁ = s' i := stretch_left _ _ _ _
  have hr i : T i s₂ = t' i := stretch_right ht _ _
  have hi (u : ℝ) (hu : u ∈ Icc s₁ s₂) (i : ι) : T i u ∈ Icc (s' i) (t' i) :=
    ⟨(hl i).ge.trans ((hm i).monotone hu.1),((hm i).monotone hu.2).trans (hr i).le⟩
  have hp (u : ℝ) (hu : u ∈ Icc s₁ s₂) :
      ∀ᶠ i in (U : Filter ι), |P u i| ≤ K+√((2*M+K)/c) :=
    hk.mono fun i h => (hc i).location h hb' (hi u hu i)
  obtain ⟨g,hg⟩ := compact_trace U P (fun u hu => ⟨_,hp u hu⟩)
  refine ⟨g,ht,?_,?_,?_⟩
  · apply tendsto_nhds_unique (hg s₁ ⟨le_rfl,ht.le⟩)
    exact ha.congr fun i => by unfold P; rw [hl,(hc i).start]
  · apply tendsto_nhds_unique (hg s₂ ⟨ht.le,le_rfl⟩)
    exact hd.congr fun i => by unfold P; rw [hr,(hc i).finish]
  intro a b d h₀ h₁ h₂ h₃
  have h₄ : a ∈ Icc s₁ s₂ := ⟨h₀,(h₁.trans h₂).le.trans h₃⟩
  have h₅ : b ∈ Icc s₁ s₂ := ⟨h₀.trans h₁.le,h₂.le.trans h₃⟩
  have h₆ : d ∈ Icc s₁ s₂ := ⟨h₀.trans (h₁.trans h₂).le,h₃⟩
  have hT (u : ℝ) : Tendsto (fun i => T i u) (U : Filter ι) (𝓝 u) :=
    stretch_limit ht hs he u
  have hlm (u v : ℝ) (hu : u ∈ Icc s₁ s₂) (hv : v ∈ Icc s₁ s₂) (huv : u < v) :=
    field_limit F huv (fun i => hm i huv) (hT u) (hT v) (hg u hu) (hg v hv)
  apply tendsto_nhds_unique (hlm a d h₄ h₆ (h₁.trans h₂))
  exact ((hlm a b h₄ h₅ h₁).add (hlm b d h₅ h₆ h₂)).congr fun i =>
    ((hc i).chain _ _ _ (hi _ h₄ i).1 (hm i h₁) (hm i h₂) (hi _ h₆ i).2).symm

def Paths (F : Passage) := ∀ s t : ℝ, s < t → ∀ x y : ℝ, ∃ g, Chain F s t x y g

theorem Joint.paths (h : Joint κ Q γ) (hc : Converges κ Q) :
    ∀ᵐ F ∂(Q : Measure Passage), Paths F := by
  obtain ⟨S,hS,hd⟩ := TopologicalSpace.exists_countable_dense R4up
  have hh : ∀ᵐ F ∂(Q : Measure Passage), ∀ q ∈ S,
      ∃ g, Chain F q.1.2.1 q.1.2.2.2 q.1.1 q.1.2.2.1 g :=
    (ae_ball_iff hS).mpr fun q _ => h.fixed q.property _ _
  filter_upwards [hh,h.bounds hc] with F hf hb s t ht x y
  obtain ⟨q,hq,hl⟩ := mem_closure_iff_seq_limit.mp (hd ⟨(x,s,y,t),ht⟩)
  choose G hG using fun i => hf (q i) (hq i)
  have hu := (tendsto_subtype_rng.mp hl).mono_left (Ultrafilter.of_le _)
  exact chain_limit hb ht hu.snd_nhds.fst_nhds hu.snd_nhds.snd_nhds.snd_nhds
    hu.fst_nhds hu.snd_nhds.snd_nhds.fst_nhds hG

end
end KPZ.ReferenceCompact
