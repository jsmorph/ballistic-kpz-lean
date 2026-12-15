module

public import KPZ.ReferenceCompact.Invariants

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

def vertexAt (f : Track) (a : ℤ) : ℤ := f (2*a.toNat) - a

theorem piece (h : Optimal z f i j m) (ha : 0 ≤ a₀) (hb : a₀ ≤ b₀)
    (hc : 2*b₀ ≤ (m:ℤ)) :
    arc a₀ b₀ (vertexAt f a₀) (vertexAt f b₀) z =
      price z f (2*b₀.toNat) - price z f (2*a₀.toNat) := by
  have hs : 2*b₀.toNat ≤ m := by omega
  have hp : Optimal z f i (f (2*b₀.toNat)) (2*b₀.toNat) := by
    let s := 2*b₀.toNat
    have he : m = s+(m-s) := by unfold s;omega
    rw [he] at h
    exact h.split.1
  have he : 2*b₀.toNat = 2*a₀.toNat + span a₀ b₀ := by unfold span;omega
  have ht : Optimal z f i (f (2*b₀.toNat)) (2*a₀.toNat + span a₀ b₀) := he ▸ hp
  have hg := ht.split.2.score
  have hd : delay (2*a₀.toNat) z = advance (2*a₀) z := by
    unfold delay advance
    rw [show (↑(2*a₀.toNat:ℕ):ℤ) = 2*a₀ by omega]
  have hu := price_split z f (2*a₀.toNat) (span a₀ b₀)
  rw [← he,hg,hd] at hu
  unfold arc vertexAt
  rw [sub_add_cancel,sub_add_cancel,hu]
  ring

theorem coord_zero (n : ℕ) : coord n 0 = 0 := by simp [coord]

theorem segment (h : Optimal z f i j (2*half τ.val n)) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) (ht : c ≤ τ.val) :
    arc (coord n a) (coord n c) (vertexAt f (coord n a)) (vertexAt f (coord n c)) z =
      arc (coord n a) (coord n b) (vertexAt f (coord n a)) (vertexAt f (coord n b)) z +
      arc (coord n b) (coord n c) (vertexAt f (coord n b)) (vertexAt f (coord n c)) z := by
  have h₁ := coord_mono n ha
  have h₂ := coord_mono n hb
  have h₃ := coord_mono n hc
  have h₄ := coord_mono n ht
  rw [coord_zero] at h₁
  rw [coord_half n τ.property.le] at h₄
  rw [piece h h₁ (h₂.trans h₃) (by omega),piece h h₁ h₂ (by omega),
    piece h (h₁.trans h₂) h₃ (by omega)]
  ring

end
end KPZ.ReferenceCompact
