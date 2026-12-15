module

public import KPZ.Brownian.Limit
public import KPZ.Response.Mixed

@[expose] public section

namespace KPZ.Brownian

open MeasureTheory ProbabilityTheory Filter Topology Real
open Profiles
open scoped NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability Equilibrium
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ} {A W : Curve} {σ : LineLaw}
    {ν : FieldLaw} {ι : Type} [Fintype ι] [Nonempty ι] {a b : ℝ}

open Response

def best (z : ι → ℤ) (p : ι → ℝ) (y : Heights) :=
  Finset.univ.sup' Finset.univ_nonempty fun i => walk (z i) y + p i

theorem list_bound {R : ℕ} {ε : ℝ} (hm : MixedAt (stationaryLaw ρ) R ε)
    {j k : ℤ} (hj : j ∈ window 0 R) (hk : k ∈ window 0 R) (hjk : j ≤ k)
    (z : ι → ℤ) (p : ι → ℝ) (hz : ∀ i, z i ∈ window 0 R ∧ z i ≤ j) :
    |∫ w, (best z p (realSlopes w) - walk j (realSlopes w)) *
      (walk k (realSlopes w) - walk j (realSlopes w)) ∂(ρ : Measure Profile)| ≤ ε := by
  let e : ι → ℤ := fun i => (Fintype.equivFin ι i).val
  have he : Function.Injective e := by
    intro i j h
    apply (Fintype.equivFin ι).injective
    exact Fin.ext (Int.ofNat_inj.mp h)
  let z' := Function.extend e z 0
  let p' := Function.extend e p 0
  let I := Finset.univ.image e
  have hI : I.Nonempty := Finset.univ_nonempty.image _
  have hz' (l) (hl : l ∈ I) : z' l ∈ window 0 R ∧ z' l ≤ j := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    rw [show z' (e i) = z i from he.extend_apply _ _ _]
    exact hz i
  have h := hm j k hj hk hjk I hI z' hz' p'
  have hM := pricedMax_measurable (F := walk ∘ z') (fun i => measurable_walk _) hI p'
  have hF : Measurable (fun x => (pricedMax (walk ∘ z') I hI p' x - walk j x) *
      (walk k x - walk j x)) := (hM.sub (measurable_walk j)).mul ((measurable_walk k).sub (measurable_walk j))
  unfold stationaryLaw at h
  rw [integral_map measurable_realSlopes.aemeasurable hF.aestronglyMeasurable] at h
  have heq (y) : pricedMax (walk ∘ z') I hI p' y = best z p y := by
    unfold pricedMax I
    rw [Finset.sup'_image]
    simp only [best, Function.comp_apply, z', p', he.extend_apply]
  simpa only [heq] using h

theorem option_best (z : Option ι → ℤ) (p : Option ι → ℝ) (y : Heights) :
    best z p y = max (walk (z none) y + p none) (best (z ∘ some) (p ∘ some) y) := by
  unfold best
  apply le_antisymm
  · apply Finset.sup'_le
    rintro (_|i) _
    · apply le_max_left
    · exact (Finset.le_sup' (fun k => walk ((z ∘ some) k) y + (p ∘ some) k)
        (Finset.mem_univ i)).trans (le_max_right _ _)
  · apply max_le
    · exact Finset.le_sup' (fun k => walk (z k) y + p k) (Finset.mem_univ none)
    · apply Finset.sup'_le
      exact fun i _ => Finset.le_sup' (fun k => walk (z k) y + p k) (Finset.mem_univ (some i))

end
end KPZ.Brownian
