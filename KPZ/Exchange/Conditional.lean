module

public import KPZ.Exchange.Safety
public import KPZ.Exchange.Character
public import KPZ.Transition.Output

@[expose] public section

namespace KPZ.Exchange

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ : LineLaw} {P Q R : FieldLaw} {n m : ℕ} {s t r : Time}
  {p q y x z u δ D : ℝ} {f g : Line} {F G : Passage} {w : Pair}

open Flat (Double)
open TiltLaw (advance more)
variable {h : ℝ} {v : Double}

def probe (a : Fin n → ℝ) (b : Line → ℝ) (w : Line × (Fin n → ℝ)) :=
  test a (b w.1) w.2

theorem measurable_probe (a : Fin n → ℝ) {b : Line → ℝ} (hb : Measurable b) :
    Measurable (probe a b) :=
  (continuous_test a).measurable.comp ((hb.comp measurable_fst).prodMk measurable_snd)

theorem output_law (hp : Normalized σ P) (hq : Normalized σ Q)
    (hs : Flat.Growth σ) (ha : Transition.Agreement σ P Q r) (s : Time) (p : ℝ) :
    ∀ᵐ v ∂((σ.prod Q).prod P : Measure Double),
      IdentDistrib (Transition.output r (full s p v.1)) (Transition.output r (full s p v.1))
        (P : Measure Passage) (Q : Measure Passage) := by
  have hl (R : FieldLaw) (hr : Normalized σ R) :
      ∀ᵐ w ∂(σ.prod Q : Measure Pair), ∀ᵐ F ∂(R : Measure Passage),
        localized r (full s p w,F) := by
    have hi := full_local hq hr s r p
    rw [ProbabilityMeasure.toMeasure_prod] at hi
    filter_upwards [Measure.ae_ae_of_ae_prod hi] with w hw
    exact hw.mono fun _ hx => hx.1
  have hm : MeasurePreserving Prod.fst ((σ.prod Q).prod P : Measure Double) (σ.prod Q) :=
    measurePreserving_fst
  filter_upwards [hm.quasiMeasurePreserving.ae (hl P hp),
    hm.quasiMeasurePreserving.ae (hl Q hq)] with v hl hr
  exact ha.output hp hq hs _ hl hr

private theorem replace_test
    (a d : Fin n → ℝ) (b δ : ℝ) (A : Prop) (B : Passage → Prop)
    (X Y : Passage → Fin n → ℝ) (hm : Measurable X) (hy : Measurable Y)
    (hl : IdentDistrib Y Y (P : Measure Passage) (Q : Measure Passage))
    (hx : ∀ i, IdentDistrib (fun F => X F i) (fun F => X F i)
      (P : Measure Passage) (Q : Measure Passage))
    (he : ∀ F, B F → A → Y F = X F) (hv : ∀ F, B F → ∀ i, |X F i-d i| ≤ δ) :
    ∃ g : Passage → ℂ,
      Integrable g (P : Measure Passage) ∧ Integrable g (Q : Measure Passage) ∧
      (∫ F, g F ∂(P : Measure Passage)) = (∫ F, g F ∂(Q : Measure Passage)) ∧
      ∀ F, ‖test a b (X F)-g F‖ ≤ 2+n*2 ∧ (B F →
        ‖test a b (X F)-g F‖ ≤ ((∑ i, |a i|)*δ)^2 ∧ (A → test a b (X F) = g F)) := by
  by_cases ha : A
  · have ht : Measurable (test a b) := (continuous_test a).measurable.comp measurable_prodMk_left
    have hj (R : FieldLaw) :
        Integrable (test a b ∘ Y) (R : Measure Passage) :=
      Integrable.of_bound (ht.comp hy).aestronglyMeasurable 1
        (ae_of_all _ fun _ => (norm_test _ _ _).le)
    refine ⟨_,hj P,hj Q,(hl.comp ht).integral_eq,fun F => ?_⟩
    simp only [Function.comp_apply]
    refine ⟨(norm_sub_le _ _).trans (by simp only [norm_test]; linarith [Nat.cast_nonneg (α:=ℝ) n]),fun hF => ?_⟩
    rw [he F hF ha,sub_self,norm_zero]
    exact ⟨sq_nonneg _,fun _ => rfl⟩
  have hi (R : FieldLaw) :
      Integrable (fun F => linearPart a b d (X F)) (R : Measure Passage) :=
    Integrable.of_bound ((continuous_linearPart _ _ _).measurable.comp hm).aestronglyMeasurable
      (1+n*2) (ae_of_all _ fun _ => norm_linearPart _ _ _ _)
  refine ⟨_,hi P,hi Q,linearPart_eq _ _ _ hm hx,fun F => ?_⟩
  refine ⟨(norm_sub_le _ _).trans ((add_le_add (norm_test _ _ _).le
    (norm_linearPart _ _ _ _)).trans_eq (by ring)),fun hF => ?_⟩
  exact ⟨test_linearPart a b (hv F hF),fun h' => (ha h').elim⟩

theorem conditional (hp : Normalized σ P) (hq : Normalized σ Q)
    (hs : Flat.Growth σ) (ha : Transition.Agreement σ P Q r)
    (s t : Time) (p y a : Fin n → ℝ) (b : Line → ℝ) (q u h : ℝ) :
    ∀ᵐ v ∂((σ.prod Q).prod P : Measure Double), ∃ g : Passage → ℂ,
      Integrable g (P : Measure Passage) ∧ Integrable g (Q : Measure Passage) ∧
      (∫ F, g F ∂(P : Measure Passage)) = (∫ F, g F ∂(Q : Measure Passage)) ∧
      ∀ F, let z := probe a b (inserted s r t p y (v,F))
           ‖z-g F‖ ≤ 2+n*2 ∧ (Sound s r t p y q u h (v,F) →
              ‖z-g F‖ ≤ ((∑ i, |a i|)*(u*h/2))^2 ∧
              (Aligned s t p y q u h v → z = g F)) := by
  filter_upwards [output_law hp hq hs ha s q,
    ae_all_iff.mpr (fun i => output_law hp hq hs ha s (p i))] with v hl hl'
  let X (F : Passage) (i : Fin n) := middle s r t (p i) (y i) v F
  let d (i : Fin n) := through s t (p i) (y i) v
  let c := b v.1.1
  let U (g : Line) (i : Fin n) := surrogate s t (p i) q (y i) u h v g
  have hu : Measurable U := Measurable.of_eval fun i =>
    (continuous_surrogate s t (p i) q (y i) u h v).measurable
  have hm : Measurable X := by
    apply Measurable.of_eval
    intro i
    simpa only [X,Function.comp_def,Function.uncurry_apply_pair] using
      (measurable_middle s r t (p i) (y i)).comp (measurable_prodMk_left (x := v))
  have hx (i) : IdentDistrib (fun F => X F i) (fun F => X F i)
      (P : Measure Passage) (Q : Measure Passage) := by
    have he := (hl' i).comp (show Measurable (fun g : Line => Profiles.evolve t (g,v.2) (y i))
      from (ContinuousMap.measurable_eval _).comp ((measurable_evolve t).comp
        (measurable_id.prodMk measurable_const)))
    simpa only [Function.comp_def,Transition.output,X,middle] using he
  simp only [probe,inserted]
  refine replace_test a d c (u*h/2) (Aligned s t p y q u h v)
    (fun F => Sound s r t p y q u h (v,F)) X
    (U ∘ Transition.output r (full s q v.1)) hm (hu.comp (Transition.measurable_output _ _))
    (hl.comp hu) hx ?_ ?_
  · intro F hF hv
    unfold Sound at hF
    simp only [U,X,Function.comp_apply,Transition.output]
    exact funext fun i => (hF i).surrogate_eq (hv i)
  intro F hF i
  unfold Sound at hF
  exact (hF i).change

end
end KPZ.Exchange
