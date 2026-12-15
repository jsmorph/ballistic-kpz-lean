module

public import KPZ.ReferenceCompact.Pad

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

theorem pad_right (hf : Superadditive (Laws.reverseField F))
    (he : ∀ i, 0 ≤ e i) (hs : Summable e)
    (hh : ∀ i ≥ n, Small K (e i) i (Laws.reverseField F))
    (ha : -K ≤ b) (hb : b ≤ K-1) (ht : a < b) (x : ℝ) (hy : |y| ≤ K) :
    fieldAt F a b ht x y ≤ fieldAt F a (-edge n (-b))
      (ht.trans_le (by linarith only [edge_le n (-b)])) x y + ∑' i, e i := by
  have h := pad_left hf he hs hh (by linarith only [hb] : -K+1 ≤ -b)
    (by linarith only [ha]) (neg_lt_neg ht) hy x
  simpa only [Laws.reverseField,Laws.invert,fieldAt,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,neg_neg] using h

def NearDiagonal (F : Passage) (K : ℝ) :=
  ∃ A : ℝ, ∀ᶠ n in atTop, ∀ s t : ℝ, -K ≤ s → ∀ h : s < t, t ≤ K →
    t-s ≤ step n → ∀ x y : ℝ, |x| ≤ K → |y| ≤ K →
      fieldAt F s t h x y ≤ A - (y-x)^2/(16*step n)

theorem near_of_mesh (hf : Superadditive F) (hr : Superadditive (Laws.reverseField F))
    (hm : Mesh (K+1) F) (hm' : Mesh (K+1) (Laws.reverseField F)) : NearDiagonal F K := by
  obtain ⟨e,he,hs,hh⟩ := hm
  obtain ⟨d,hd,ht,hk⟩ := hm'
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hh.and hk)
  refine ⟨(∑' i, e i)+(∑' i, d i)+(∑' i, e i),?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn a b ha hab hb hstep x y hx hy
  have hh' i (hi : n ≤ i) := (hm i (hn.trans hi)).1
  have hk' i (hi : n ≤ i) := (hm i (hn.trans hi)).2
  have hx' := hx.trans (le_add_of_nonneg_right zero_le_one)
  have hy' := hy.trans (le_add_of_nonneg_right zero_le_one)
  have h₁ := pad_left hf he hs hh' (by linarith only [ha] : -(K+1)+1 ≤ a)
    (by linarith only [hab,hb]) hab hx' y
  have hl := (edge_le n a).trans_lt hab
  have h₂ := pad_right hr hd ht hk' (by linarith only [ha,hab] : -(K+1) ≤ b)
    (by linarith only [hb]) hl x hy'
  have hf' : edge n a < -edge n (-b) := by linarith only [hl,edge_le n (-b)]
  have h₃ := (hh' n le_rfl (edge n a) (-edge n (-b))
    (by linarith only [le_edge n a,ha,step_le n])
    (by linarith only [le_edge n (-b),hb,step_le n])
    (tick_edge _ _) (tick_edge _ _).negate hf'
    (by linarith only [le_edge n a,le_edge n (-b),hstep,step_pos n]) x hx').2 y
  linarith only [h₁,h₂,h₃,hs.le_tsum n (fun j _ => he j)]

def DiagonalUpper (F : Passage) := ∀ K : ℕ, NearDiagonal F K

theorem Joint.near (h : Joint κ Q γ) :
    ∀ᵐ F ∂(Q : Measure Passage), DiagonalUpper F := by
  have h₁ := h.super.and (ae_all_iff.mpr h.mesh)
  filter_upwards [h₁,h.reversal.quasiMeasurePreserving.ae h₁] with F hf hr K
  exact near_of_mesh hf.1 hr.1 (by simpa using hf.2 (K+1)) (by simpa using hr.2 (K+1))

end
end KPZ.ReferenceCompact
