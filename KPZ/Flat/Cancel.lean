module

public import KPZ.Flat.Bridge

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

open Jump (Triple character)

variable {m : ℕ} {l : ℝ} {β z : Fin m → ℝ} {σ : LineLaw} {P Q : FieldLaw}

def value (l : ℝ) (β z : Fin m → ℝ) (W : ℝ) (w : Images) :=
  character l β (w.2 0) (fun i => w.1 (z i+W))

@[fun_prop] theorem continuous_value (l : ℝ) (β z : Fin m → ℝ) (W : ℝ) :
    Continuous (value l β z W) :=
  (Jump.continuous_character l β).comp
    (((continuous_eval_const (F := Line) 0).comp continuous_snd).prodMk
      (continuous_pi fun i => (continuous_eval_const (z i+W)).comp continuous_fst))

theorem character_sub (h : l + ∑ i, β i = 0) (x : ℝ) (y : Fin m → ℝ) (c : ℝ) :
    character l β (x-c) (fun i => y i-c) = character l β x y := by
  simp only [character,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  congr 3
  linear_combination -c*h

theorem value_pin (h : l + ∑ i, β i = 0) (z : Fin m → ℝ) (W : ℝ) (w : Images) :
    value l β z W (pin w) = value l β z W w :=
  character_sub h (w.2 0) (fun i => w.1 (z i+W)) (w.1 0)

theorem outer_pin (h : l + ∑ i, β i = 0) (z : Fin m → ℝ) (W : ℝ)
    (s t : Time) (v : Images) (L R : Passage) (hL : Good L) (hR : Good R)
    (hf : Sublinear v.1) (hg : Sublinear v.2) :
    value l β z W (outer s t (pin v,L,R)) = value l β z W (outer s t (v,L,R)) := by
  have hs (x : ℝ) : back s ((pin v).1,L) x = back s (v.1,L) x - v.1 0 := by
    have he : ∀ u, (-(pin v).1) u = (-v.1) u + v.1 0 := by
      intro u
      simp [pin]
      ring
    change -Profiles.evolve s (-(pin v).1,L) x = -Profiles.evolve s (-v.1,L) x - v.1 0
    rw [hL.shift s (neg_growth hf) he]
    ring
  have ht : Profiles.evolve t ((pin v).2,R) 0 = Profiles.evolve t (v.2,R) 0 - v.1 0 :=
    hR.shift t hg (d := -(v.1 0)) (fun _ => rfl) _
  simp only [value,outer,hs,ht]
  exact character_sub h _ (fun i => back s (v.1,L) (z i+W)) _

theorem back_growth (h : Normalized σ Q) (hs : Growth σ) (τ : Time) :
    ∀ᵐ w ∂(σ.prod Q : Measure Pair), Sublinear (back τ w) := by
  filter_upwards [(sign_law h.brownian Q).quasiMeasurePreserving.ae (evolved_growth h hs τ)]
    with w hw
  exact neg_growth hw

theorem Adjoint.rewrite (ha : Adjoint σ Q) (hP : Normalized σ P) (hQ : Normalized σ Q)
    (hs : Growth σ) (h : l + ∑ i, β i = 0) (z : Fin m → ℝ) (W : ℝ) (τ s t : Time) :
    IdentDistrib (value l β z W ∘ forward τ s t) (value l β z W ∘ backward τ s t)
      ((σ.prod Q).prod (Q.prod P) : Measure Triple) ((σ.prod Q).prod (Q.prod P)) := by
  have hi := (with_extra (Q.prod P : Measure (Passage × Passage)) (measurable_along τ)
    (measurable_pin.comp (measurable_against τ)) (ha τ)).comp
      ((continuous_value l β z W).measurable.comp (measurable_outer s t))
  refine hi.trans (IdentDistrib.of_ae_eq hi.aemeasurable_snd ?_)
  have h₁ := back_growth hQ hs τ
  have h₂ : ∀ᵐ w ∂(σ.prod Q : Measure Pair), Sublinear w.1 :=
    Measure.quasiMeasurePreserving_fst.ae hs
  have h₃ : ∀ᵐ w ∂(Q.prod P : Measure (Passage × Passage)), Good w.1 ∧ Good w.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (good_ae hQ)).and
      (Measure.quasiMeasurePreserving_snd.ae (good_ae hP))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h₁.and h₂),
    Measure.quasiMeasurePreserving_snd.ae h₃] with w hw hv
  exact outer_pin h z W s t (against τ w.1) w.2.1 w.2.2 hv.1 hv.2 hw.1 hw.2

end
end KPZ.Flat
