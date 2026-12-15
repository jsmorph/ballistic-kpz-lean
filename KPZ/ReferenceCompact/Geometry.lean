module

public import KPZ.ReferenceCompact.Diagonal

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
open Drift (canonicalHeight canonicalHeight_pos canonicalWidth_sq canonicalHeight_cube QuadraticShape)
open Profiles (ShapeAt)
open Drift (squareCost squareCost_apply)
variable {e : ℕ → ℝ} {N₀ : ℕ}

theorem Chain.continuous (h : Chain F s₁ s₂ x y g) (hb : Bounds F) (hd : DiagonalUpper F) :
    ContinuousOn g (Icc s₁ s₂) := by
  obtain ⟨K,hK,hk⟩ := fits_eventually (ℓ := (atTop : Filter ℕ)) F h.forward
    (fun _ => h.forward) tendsto_const_nhds tendsto_const_nhds
    (tendsto_const_nhds (x := x)) (tendsto_const_nhds (x := y))
  obtain ⟨_,hk⟩ := hk.exists
  obtain ⟨M,c,he⟩ := hb K hK
  let k := ⌈K + √((2*M+K)/c)⌉₊
  have h₀ : K + √((2*M+K)/c) ≤ k := Nat.le_ceil _
  have h₁ : K ≤ k := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h₀
  obtain ⟨A,hA⟩ := hd k
  apply UniformContinuousOn.continuousOn
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have ht := (step_limit.const_mul 16).const_mul (A+K+2*M)
  rw [mul_zero,mul_zero] at ht
  obtain ⟨n,hn,hδ⟩ := (hA.and
    (ht.eventually_lt_const (show (0:ℝ) < ε^2 by positivity))).exists
  have hp (u v : ℝ) (hu : u ∈ Icc s₁ s₂) (hv : v ∈ Icc s₁ s₂)
      (huv : u < v) (hs : dist u v < step n) : dist (g u) (g v) < ε := by
    rw [dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr huv)] at hs
    rw [dist_comm,Real.dist_eq]
    have hh := hn u v (((neg_le_neg h₁).trans hk.left).trans hu.1) huv
      ((hv.2.trans hk.right).trans h₁) hs.le _ _ ((h.location hk he hu).trans h₀)
      ((h.location hk he hv).trans h₀)
    have hl := h.lower hk he hu.1 huv hv.2
    have hh' : (g v-g u)^2/(16*step n) ≤ A+K+2*M := by linarith only [hh,hl]
    have ht' := (div_le_iff₀ (mul_pos (by norm_num) (step_pos n))).mp hh'
    exact abs_lt_of_sq_lt_sq (ht'.trans_lt hδ) hε.le
  refine ⟨step n,step_pos n,fun u hu v hv huv => ?_⟩
  rcases lt_trichotomy u v with ht'|rfl|ht'
  · exact hp u v hu hv ht' huv
  · rwa [dist_self]
  rw [dist_comm] at huv ⊢
  exact hp v u hv hu ht' huv

theorem geometry_of_chains (hm : Monge F) (hs : Superadditive F) (hp : Paths F)
    (hb : Bounds F) (hd : DiagonalUpper F) : Geometry F := by
  refine ⟨hm,?_,?_⟩
  · intro s u t hu ht x y
    obtain ⟨g,hg⟩ := hp _ _ (hu.trans ht) x y
    refine ⟨⟨g u,(hg.cut hu ht).symm⟩,?_⟩
    rintro _ ⟨z,rfl⟩
    exact hs _ _ _ hu ht x z y
  intro s t ht x y
  obtain ⟨g,hg⟩ := hp s t ht x y
  exact ⟨g,ht,hg.start,hg.finish,hg.continuous hb hd,hg.chain⟩

theorem Joint.geometry (h : Joint κ Q γ) (hc : Converges κ Q) :
    ∀ᵐ F ∂(Q : Measure Passage), Geometry F := by
  filter_upwards [h.monge,h.super,h.paths hc,h.bounds hc,h.near] with F hm hs hp hb hd
  exact geometry_of_chains hm hs hp hb hd

end
end KPZ.ReferenceCompact
