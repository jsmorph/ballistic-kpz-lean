module

public import KPZ.Response.HarrisNat
public import KPZ.Response.HarrisLimit

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

abbrev BinIndex := Tile × (Σ n : ℕ, Fin (2^n))

def reading (j : BinIndex) (y : Input) : ℕ := y j.1 j.2.1 j.2.2

theorem input_borel : BorelSpace Input := Pi.borelSpace (X := fun _ : Tile => Counts)

theorem reading_continuous (j : BinIndex) : Continuous (reading j) := by
  unfold reading
  fun_prop

theorem reading_le_iff {y w : Input} : (∀ j, reading j y ≤ reading j w) ↔ y ≤ w :=
  ⟨fun h i n k => h (i,⟨n,k⟩),fun h j => h j.1 j.2.1 j.2.2⟩

private theorem coarse {m n : ℕ} (h : m ≤ n) :
    ∃ f : Row n → Row m, Monotone f ∧ ∀ᵐ y ∂law, ∀ i, y i m = f (y i n) := by
  induction h with
  | refl => exact ⟨id,monotone_id,ae_of_all _ fun _ _ => rfl⟩
  | @step n _ ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨f ∘ merge n,hf.comp (fun _ _ h i => Nat.add_le_add (h (left i)) (h (right i))),?_⟩
    filter_upwards [he,ae_all_iff.mpr (input_merge n)] with y h₁ h₂ i
    rw [h₁ i,h₂ i]
    rfl

theorem restricted_counts (n : ℕ) (I : Finset (Tile × Fin (2^n))) :
    MeasurePreserving (fun y : Input => fun p : I => y p.val.1 n p.val.2)
      law (Measure.pi fun _ => poissonMeasure (rate n)) := by
  have hk : MeasurePreserving (MeasurableEquiv.curry Tile (Fin (2^n)) ℕ)
      (Measure.infinitePi (fun _ => poissonMeasure (rate n))) (Measure.infinitePi fun _ => rowLaw n) :=
    ⟨(MeasurableEquiv.curry ..).measurable,Measure.infinitePi_map_curry (fun _ _ => poissonMeasure (rate n))⟩
  have hi : MeasurePreserving I.restrict (Measure.infinitePi (fun _ => poissonMeasure (rate n)))
      (Measure.pi fun _ => poissonMeasure (rate n)) :=
    ⟨I.measurable_restrict,Measure.infinitePi_map_restrict _⟩
  exact hi.comp ((hk.symm _).comp (input_level n))

/-- Every finite family of counts is an increasing function of the independent
Poisson counts in a common dyadic refinement. -/
theorem associated : Transport.Associated law reading := by
  intro J _ d U V hu hv
  let n := Finset.univ.sup (fun j => (d j).2.1)
  let I : Finset (Tile × Fin (2^n)) :=
    (Finset.univ.image (fun j => (d j).1)) ×ˢ Finset.univ
  let ix := fun (j : J) (k : Fin (2^n)) => (⟨((d j).1,k),Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),Finset.mem_univ k⟩⟩ : I)
  have hn (j : J) : (d j).2.1 ≤ n := Finset.le_sup (f := fun j => (d j).2.1) (Finset.mem_univ j)
  choose f hf he using fun j => coarse (hn j)
  let g := fun (z : I → ℕ) (j : J) => f j (fun k => z (ix j k)) (d j).2.2
  have hg : Monotone g := fun _ _ h j => hf j (fun k => h (ix j k)) _
  let obs := fun (y : Input) (p : I) => y p.val.1 n p.val.2
  have hobs : (fun (y : Input) j => reading (d j) y) =ᵐ[law] g ∘ obs :=
    (ae_all_iff.mpr he).mono fun _ h => funext fun j => congrFun (h j (d j).1) _
  have h (A : Set (J → ℕ)) : law.real (Transport.projection reading d A) =
      (Measure.pi (fun _ => poissonMeasure (rate n))).real (g ⁻¹' A) :=
    (measureReal_congr (hobs.preimage A)).trans ((restricted_counts n I).measureReal_preimage
      (Set.to_countable (g ⁻¹' A)).measurableSet.nullMeasurableSet)
  change _ ≤ law.real (Transport.projection reading d (U ∩ V))
  rw [h U,h V,h (U ∩ V)]
  exact Transport.harris_pi _ (hu.preimage hg) (hv.preimage hg)

end Coordinates

end Response

end
end KPZ
