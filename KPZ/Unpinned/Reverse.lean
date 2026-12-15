module

public import KPZ.Unpinned.Pair

@[expose] public section

namespace KPZ.Unpinned

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
noncomputable section

variable {σ : LineLaw} {ν : FieldLaw} {τ : Time}
  {w : Pair} {f g : Line} {F : Passage}

open Flat Set

def transpose (τ : Time) (F : Passage) : Passage :=
  Laws.reverseField (shiftField 0 τ.val F)

theorem transpose_at (τ : Time) (F : Passage) (x y : ℝ) :
    fieldAt (transpose τ F) 0 τ.val τ.property y x = fieldAt F 0 τ.val τ.property x y := by
  simp [transpose,Laws.reverseField,Laws.invert,shiftField,fieldAt]

def reflect (τ : Time) (w : Pair) : Pair := (w.1,transpose τ w.2)

@[fun_prop] theorem continuous_reflect (τ : Time) : Continuous (reflect τ) := by
  unfold reflect transpose Laws.reverseField shiftField
  fun_prop

theorem reflect_law (h : Normalized σ ν) (τ : Time) :
    MeasurePreserving (reflect τ) ((law σ).prod (ν : Measure Passage))
      ((law σ).prod (ν : Measure Passage)) :=
  (MeasurePreserving.id _).prod (h.field.reversal.comp (h.field.translations 0 τ.val))

def reverse (τ : Time) (w : Pair) : Line := back τ (reflect τ w)

@[fun_prop] theorem measurable_reverse (τ : Time) : Measurable (reverse τ) :=
  (measurable_back _).comp (continuous_reflect τ).measurable

theorem reverse_min (h : Normalized σ ν) (τ : Time) :
    ∀ᵐ w ∂(law σ).prod (ν : Measure Passage), ∀ x,
      IsLeast (range fun y => w.1 y - fieldAt w.2 0 τ.val τ.property x y) (reverse τ w x) := by
  have hm := (full_sign h.brownian ν).comp (reflect_law h τ)
  filter_upwards [hm.quasiMeasurePreserving.ae (full_local h τ)] with w hw x
  have ht (y : ℝ) : offer τ (sign (reflect τ w)) x y =
      -(w.1 y - fieldAt w.2 0 τ.val τ.property x y) := by
    simp [offer,sign,reflect,transpose_at]
    ring
  obtain ⟨⟨y,hy⟩,hl⟩ := (show localized τ (sign (reflect τ w)) from hw).maximizes x
  rw [reverse,back,ContinuousMap.neg_apply,← hy,ht,neg_neg]
  refine ⟨mem_range_self y,?_⟩
  rintro _ ⟨z,rfl⟩
  have hh := hl (mem_range_self z)
  rw [← hy,ht,ht] at hh
  exact neg_le_neg_iff.mp hh

theorem joint (h : Normalized σ ν) (ha : Adjoint σ ν) (τ : Time) :
    IdentDistrib (fun w : Pair => (w.1,Profiles.evolve τ w))
      (fun w : Pair => (reverse τ w,w.1))
      ((law σ).prod (ν : Measure Passage)) ((law σ).prod (ν : Measure Passage)) :=
  (full_adjoint h ha τ).trans (via (reflect_law h τ) (measurable_against _)).symm

theorem preserves (h : Normalized σ ν) (ha : Adjoint σ ν) (τ : Time) :
    MeasurePreserving (Profiles.evolve τ) ((law σ).prod (ν : Measure Passage)) (law σ) ∧
    MeasurePreserving (reverse τ) ((law σ).prod (ν : Measure Passage)) (law σ) := by
  have hf : MeasurePreserving Prod.fst ((law σ).prod (ν : Measure Passage)) (law σ) :=
    measurePreserving_fst
  have he := joint h ha τ
  exact ⟨⟨measurable_evolve τ,(he.comp measurable_snd).map_eq.trans hf.map_eq⟩,
    ⟨measurable_reverse τ,(he.comp measurable_fst).map_eq.symm.trans hf.map_eq⟩⟩

end
end KPZ.Unpinned
