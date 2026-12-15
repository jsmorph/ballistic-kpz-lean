module

public import KPZ.Reconstruction.Conditional

@[expose] public section

namespace KPZ.Reconstruction

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time} {m : ℕ}

open Flat.Tents

variable {ι : Type} [Fintype ι] [Nonempty ι] {z d : ι → ℝ}

def values (τ : Time) (p y : Fin m → ℝ) (z d : ι → ℝ) (F : Passage) :=
  fun i => optimum z d (offer τ (linearDrift (p i),F) (y i))

@[fun_prop] theorem measurable_values (τ : Time) (p y : Fin m → ℝ) (z d : ι → ℝ) :
    Measurable (values τ p y z d) := by
  refine Measurable.of_eval fun i => ?_
  have h := Finset.measurable_sup' Finset.univ_nonempty
    (f := fun j (F : Passage) => d j + offer τ (linearDrift (p i),F) (y i) (z j))
    (fun _ _ => by fun_prop)
  convert h using 1
  funext F
  simp only [values,optimum,Finset.sup'_apply]

theorem loss {F : Passage} {η : ℝ} (h : Free.Coercive η (Laws.reverseField F)) (hη : 0 < η)
    (τ : Time) (p y : ℝ) : ∃ A : ℝ, ∀ x, offer τ (linearDrift p,F) y x + 1*|x| ≤ A := by
  let U (q : ℝ) := Profiles.evolve τ (linearDrift q,F) y
  have hu (q x : ℝ) : offer τ (linearDrift q,F) y x ≤ U q := by
    have hl := Stationary.localization (f := linearDrift q) (p := q) h hη
      (by rw [sub_self]; exact sublinear_zero) τ
    exact (hl.maximizes y).2 (mem_range_self _)
  refine ⟨max (U (p+1)) (U (p-1)),fun x => ?_⟩
  rcases le_total 0 x with hx|hx
  · refine le_max_of_le_left (le_trans (le_of_eq ?_) (hu (p+1) x))
    simp only [offer,linearDrift_apply,abs_of_nonneg hx]
    ring
  refine le_max_of_le_right (le_trans (le_of_eq ?_) (hu (p-1) x))
  simp only [offer,linearDrift_apply,abs_of_nonpos hx]
  ring

theorem peaks_limit (hp : Normalized σ P) (τ : Time) (p y : Fin m → ℝ)
    (hz : Function.Injective z) {f : ℕ → Line}
    (hn : ∀ n, Flat.NearZero (Flat.scale n) (f n))
    (hs : ∀ n, Sublinear (f n + perturbation z d n)) :
    ∀ᵐ F ∂(P : Measure Passage), Tendsto
      (fun n i => output τ p y (f n + perturbation z d n) F i - offset z d n)
      atTop (𝓝 (values τ p y z d F)) := by
  obtain ⟨η,hη,hF⟩ := hp.coercivity
  filter_upwards [hp.field.reversal.quasiMeasurePreserving.ae hF] with F hK
  refine tendsto_pi_nhds.mpr fun i => ?_
  obtain ⟨A,hA⟩ := loss hK hη τ (p i) (y i)
  apply comparison zero_lt_one hA (by fun_prop) hz d hn
  intro n
  let g := f n + perturbation z d n + linearDrift (p i)
  have he (x : ℝ) : f n x + peaks z d n x + offer τ (linearDrift (p i),F) (y i) x - n =
      offer τ (g,F) (y i) x - offset z d n := by
    simp only [offer,g,ContinuousMap.add_apply]
    linarith only [centered z d n x]
  have hl := Stationary.localization (f := g) (p := p i) hK hη
    (by unfold g; rw [add_sub_cancel_right]; exact hs n) τ
  obtain ⟨⟨x,hx⟩,hu⟩ := hl.maximizes (y i)
  constructor
  · exact ⟨x,(he x).trans (congrArg (· - offset z d n) hx)⟩
  rintro _ ⟨x,rfl⟩
  exact (he x).trans_le (sub_le_sub_right (hu (mem_range_self x)) _)

theorem Agreement.peaks (ha : Agreement σ P Q) (hp : Normalized σ P) (hq : Normalized σ Q)
    (hs : Flat.Growth σ) (τ : Time) (p y : Fin m → ℝ)
    (hz : Function.Injective z) (d : ι → ℝ) :
    IdentDistrib (values τ p y z d) (values τ p y z d) (P : Measure Passage) (Q : Measure Passage) := by
  obtain ⟨f,hf⟩ := choose_inputs hp.brownian hs z d (ha.inputs τ p y)
  exact identify (fun n => (hf n).2.2.comp (u := fun v i => v i - offset z d n) (by fun_prop))
    (measurable_values τ p y z d)
    (peaks_limit hp τ p y hz (fun n => (hf n).1) (fun n => (hf n).2.1))
    (peaks_limit hq τ p y hz (fun n => (hf n).1) (fun n => (hf n).2.1))

end
end KPZ.Reconstruction
