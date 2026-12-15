module

public import KPZ.Unpinned.Reverse
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice

@[expose] public section

namespace KPZ.Unpinned

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}

open Comparison.Endpoint Set
open scoped Pointwise

variable {x y C p u : ℝ} {S : Set ℝ}

theorem transpose_law (h : Normalized σ ν) (τ : Time) :
    MeasurePreserving (transpose τ) (ν : Measure Passage) ν :=
  h.field.reversal.comp (h.field.translations 0 τ.val)

@[simp] theorem transpose_twice (τ : Time) (F : Passage) :
    transpose τ (transpose τ F) = F := by
  ext z
  simp [transpose,Laws.reverseField,Laws.invert,shiftField]

def flipped (τ : Time) (w : Pair) := Flat.sign (reflect τ w)

theorem flipped_law (h : Normalized σ ν) (τ : Time) :
    MeasurePreserving (flipped τ) (σ.prod ν : Measure Pair) (σ.prod ν) :=
  (Flat.neg_law h.brownian).prod (transpose_law h τ)

theorem flipped_drift (τ : Time) (g : Line) (w : Pair) :
    flipped τ (addDrift g w) = addDrift (-g) (flipped τ w) := by
  ext x <;> simp [flipped,Flat.sign,reflect,addDrift,add_comm]

def reverseOffer (τ : Time) (w : Pair) (y x : ℝ) :=
  w.1 x - fieldAt w.2 0 τ.val τ.property y x

theorem reverseOffer_eq (τ : Time) (w : Pair) (y x : ℝ) :
    reverseOffer τ w y x = -offer τ (flipped τ w) y x := by
  simp [reverseOffer,offer,flipped,Flat.sign,reflect,transpose_at]
  ring

theorem infimum (hs : S.Nonempty) (hb : BddAbove (offer τ (flipped τ w) y '' S)) :
    sInf (reverseOffer τ w y '' S) = -sSup (offer τ (flipped τ w) y '' S) := by
  rw [← csInf_neg (hs.image _) hb,← Set.image_neg_eq_neg,Set.image_image]
  exact congrArg sInf (image_congr fun x _ => reverseOffer_eq _ _ _ _)

structure ReverseBound (C p : ℝ) (τ : Time) (u : ℝ) (w : Pair) (y : ℝ) : Prop where
  least : IsLeast (range (reverseOffer τ w y)) (reverse τ w y)
  change : |reverse τ w y - w.1 y| ≤ C*u^p*canonicalHeight τ
  distance : ∀ x, reverseOffer τ w y x ≤ reverseOffer τ w y y →
    |x-y| ≤ C*u^p*canonicalWidth τ
  restrict : ∀ S : Set ℝ, y ∈ S →
    |sInf (reverseOffer τ w y '' S) - w.1 y| ≤ C*u^p*canonicalHeight τ

theorem ReverseBound.optimizer (h : ReverseBound C p τ u w y)
    (hx : reverseOffer τ w y x = reverse τ w y) : |x-y| ≤ C*u^p*canonicalWidth τ :=
  h.distance x (hx.le.trans (h.least.2 (mem_range_self y)))

theorem of_flipped (h : Bound canonicalHeight canonicalWidth C p τ u (flipped τ w) y) :
    ReverseBound C p τ u w y := by
  obtain ⟨⟨z,hz⟩,hl⟩ := h.stable.maximizes y
  have he (x : ℝ) := hl (mem_range_self x)
  have hf : reverse τ w y = -Profiles.evolve τ (flipped τ w) y := rfl
  have hg (r : ℝ) : |-r - w.1 y| = |r - (flipped τ w).1 y| := by
    rw [← abs_neg]
    simp [flipped,Flat.sign,reflect,add_comm]
  refine ⟨?_,by rw [hf,hg];exact h.change,?_,?_⟩
  · refine ⟨⟨z,by rw [reverseOffer_eq,hf,hz]⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    rw [reverseOffer_eq,hf]
    exact neg_le_neg (he x)
  · intro x hx
    rw [reverseOffer_eq,reverseOffer_eq,neg_le_neg_iff] at hx
    exact h.distance x hx
  intro S hy
  have hb : BddAbove (offer τ (flipped τ w) y '' S) := by
    refine ⟨Profiles.evolve τ (flipped τ w) y,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact he x
  rw [infimum ⟨y,hy⟩ hb,hg]
  exact h.restrict hy

def ReverseCurrent (σ : LineLaw) (ν : FieldLaw) : Prop :=
  ∀ A T : ℝ≥0, ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧
    ∀ τ : Time, τ.val ≤ T → ∀ z u : ℝ, 1 ≤ u →
      Except (σ.prod ν : Measure Pair) (C*exp (-u)) (fun w =>
        ∀ g : Line, LipschitzWith A g → ∀ y : ℝ, |y-z| ≤ canonicalWidth τ →
          ReverseBound C p τ u (addDrift g w) y)

theorem reverse_bounds (h : Normalized σ ν) : ReverseCurrent σ ν := by
  intro A T
  obtain ⟨C,p,hC,hp,hb⟩ := h.bounds A T
  refine ⟨C,p,hC,hp,fun τ ht z u hu => ?_⟩
  apply ((hb τ ht z u hu).pull (flipped_law h τ)).imp
  intro w hw g hg y hy
  apply of_flipped
  rw [flipped_drift]
  exact hw (-g) hg.neg y hy

end
end KPZ.Unpinned
