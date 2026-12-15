module

public import KPZ.Transition.Tests
public import KPZ.Flat.Cancel

@[expose] public section

namespace KPZ.Transition

open MeasureTheory ProbabilityTheory Filter Topology
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift
open Flat (Images Growth Adjoint outer pin back against)
open Jump (Triple vectorCharacter)
noncomputable section

variable {n m : ℕ} {α x : Fin n → ℝ} {β z : Fin m → ℝ} {σ : LineLaw} {P Q : FieldLaw}

theorem probe_pin (h : (∑ j, α j) + ∑ i, β i = 0) (x : Fin n → ℝ) (z : Fin m → ℝ)
    (W : ℝ) (w : Images) : probe α x β z W (pin w) = probe α x β z W w :=
  Jump.vectorCharacter_sub h (fun j => w.2 (x j)) (fun i => w.1 (z i+W)) (w.1 0)

private theorem outer_pin (h : (∑ j, α j) + ∑ i, β i = 0)
    (x : Fin n → ℝ) (z : Fin m → ℝ) (W : ℝ) (s t : Time)
    (v : Images) (L R : Passage) (hL : Flat.Good L) (hR : Flat.Good R)
    (hf : Sublinear v.1) (hg : Sublinear v.2) :
    probe α x β z W (outer s t (pin v,L,R)) = probe α x β z W (outer s t (v,L,R)) := by
  have hs (y : ℝ) : back s ((pin v).1,L) y = back s (v.1,L) y - v.1 0 := by
    have he : ∀ u, (-(pin v).1) u = (-v.1) u + v.1 0 := by
      intro u
      simp [pin]
      ring
    change -Profiles.evolve s (-(pin v).1,L) y = -Profiles.evolve s (-v.1,L) y - v.1 0
    rw [hL.shift s (Flat.neg_growth hf) he]
    ring
  have ht (y : ℝ) : Profiles.evolve t ((pin v).2,R) y = Profiles.evolve t (v.2,R) y - v.1 0 :=
    hR.shift t hg (d := -(v.1 0)) (fun _ => rfl) _
  simp only [probe,outer,hs,ht]
  exact Jump.vectorCharacter_sub h (fun j => Profiles.evolve t (v.2,R) (x j))
    (fun i => back s (v.1,L) (z i+W)) _

theorem adjoint_probe (ha : Adjoint σ Q) (hP : Normalized σ P) (hQ : Normalized σ Q)
    (hs : Growth σ) (h : (∑ j, α j) + ∑ i, β i = 0)
    (x : Fin n → ℝ) (z : Fin m → ℝ) (W : ℝ) (τ s t : Time) :
    IdentDistrib (probe α x β z W ∘ Flat.forward τ s t) (probe α x β z W ∘ Flat.backward τ s t)
      ((σ.prod Q).prod (Q.prod P) : Measure Triple) ((σ.prod Q).prod (Q.prod P)) := by
  have hi := (Flat.with_extra (Q.prod P : Measure (Passage × Passage)) (Flat.measurable_along τ)
    (Flat.measurable_pin.comp (Flat.measurable_against τ)) (ha τ)).comp
      ((continuous_probe α x β z W).measurable.comp (Flat.measurable_outer s t))
  refine hi.trans (IdentDistrib.of_ae_eq hi.aemeasurable_snd ?_)
  have h₁ := Flat.back_growth hQ hs τ
  have h₂ : ∀ᵐ w ∂(σ.prod Q : Measure Pair), Sublinear w.1 :=
    Measure.quasiMeasurePreserving_fst.ae hs
  have h₃ : ∀ᵐ w ∂(Q.prod P : Measure (Passage × Passage)), Flat.Good w.1 ∧ Flat.Good w.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (Flat.good_ae hQ)).and
      (Measure.quasiMeasurePreserving_snd.ae (Flat.good_ae hP))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h₁.and h₂),
    Measure.quasiMeasurePreserving_snd.ae h₃] with w hw hv
  exact outer_pin h x z W s t (against τ w.1) w.2.1 w.2.2 hv.1 hv.2 hw.1 hw.2

end
end KPZ.Transition
