module

public import KPZ.Reconstruction.Partition

@[expose] public section

namespace KPZ.Reconstruction

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {P Q : FieldLaw} {E : Finset ℝ} {s t u : ℝ}

def Composes (F : Passage) : Prop :=
  ∀ (s u t x y : ℝ) (hsu : s < u) (hut : u < t),
    IsLUB (range fun z => fieldAt F s u hsu x z + fieldAt F u t hut z y)
      (fieldAt F s t (hsu.trans hut) x y)

theorem rational_sup {f : ℝ → ℝ} {x : ℝ} (hf : Continuous f) (hx : IsLUB (range f) x) :
    (⨆ q : ℚ, f q) = x := by
  have hu (q : ℚ) : f q ≤ x := hx.1 (mem_range_self _)
  have hb : BddAbove (range fun q : ℚ => f q) :=
    ⟨x,by rintro _ ⟨q,rfl⟩; exact hu q⟩
  refine le_antisymm (ciSup_le hu) (hx.2 ?_)
  rintro _ ⟨z,rfl⟩
  exact Rat.denseRange_cast.induction_on (p := fun w => f w ≤ ⨆ q : ℚ, f q) z
    (isClosed_le hf continuous_const) (le_ciSup hb)

theorem factor {s t : ℝ} (hs : s ∈ E) (ht : t ∈ E) (hst : s < t) (x y : ℝ) :
    ∃ g : Panels E → ℝ, Measurable g ∧
      ∀ F, Composes F → g (adjacent E F) = fieldAt F s t hst x y := by
  by_cases h : (interior E s t).Nonempty
  · obtain ⟨u,hu⟩ := h
    obtain ⟨hE,hsu,hut⟩ := Finset.mem_filter.mp hu
    choose l hl h₁ using fun q : ℚ => factor hs hE hsu x q
    choose r hr h₂ using fun q : ℚ => factor hE ht hut q y
    refine ⟨fun w => ⨆ q, l q w + r q w, Measurable.iSup fun q => (hl q).add (hr q),?_⟩
    intro F hF
    simp only [h₁ _ F hF,h₂ _ F hF]
    exact rational_sup (by unfold fieldAt; fun_prop) (hF s u t x y hsu hut)
  let e : edges E := ⟨(s,t),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hs,ht⟩,hst,Finset.not_nonempty_iff_eq_empty.mp h⟩⟩
  exact ⟨fun w => w e (x,y),(ContinuousMap.measurable_eval _).comp (measurable_pi_apply e),
    fun _ _ => rfl⟩
termination_by (interior E s t).card
decreasing_by
  all_goals first | exact (shorter hu).1 | exact (shorter hu).2

end
end KPZ.Reconstruction
