module

public import KPZ.Reference.Means

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

theorem increase_mean (a : Rate) :
    HasMean (process a) increase (1/a.val-2) := by
  have hr : MeasurePreserving (fun w : State => (w.1,w.2 0)) (process a) (law a) :=
    measurePreserving_fst.comp (extract_law a)
  have hc : MeasurePreserving (fun w : State => (w.1 0,w.2 0 0))
      (process a) ((stepLaw a).prod (expMeasure 1)) :=
    ((measurePreserving_eval_infinitePi (fun _ : ℤ => stepLaw a) 0).prod
      (measurePreserving_eval_infinitePi (fun _ : ℤ => expMeasure 1) 0)).comp hr
  have hg := (right_mean a).comp (measurePreserving_snd (μ := leftLaw a))
  apply (((hg.comp ((split_law a).comp hc))).sub (HasMean.const _ 2)).congr _ rfl
  intro w
  have hi := right_gain (profile w.1 0) (w.2 0) 0
  rw [gradient_profile,profile_zero,sub_zero] at hi
  exact congrArg (· - 2) hi

theorem vertical_mean (a : Rate) (n : ℕ) :
    HasMean (process a) (fun w => (advance^[n] (anchored w)).2)
      (n*(1/a.val-2)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact HasMean.const _ 0
  | succ n ih =>
    apply (ih.add ((increase_mean a).comp ((tick_law a).iterate n))).congr
    · intro w
      rw [Function.iterate_succ_apply']
      simp only [advance,iterate_state]
      rfl
    · push_cast
      ring

def height (n : ℕ) (w : State) : Row := ascend n (profile w.1 0) w.2

theorem height_eq (n : ℕ) (w : State) :
    height n w = profile (tick^[n] w).1 (advance^[n] (anchored w)).2 := by
  change ascend n (initial (anchored w)) (noise (anchored w)) = _
  rw [← forward_path,initial,iterate_state]
  rfl

theorem height_gradients (a : Rate) (n : ℕ) :
    MeasurePreserving (gradient ∘ height n) (process a) (iid (stepLaw a)) := by
  have he : gradient ∘ height n = Prod.fst ∘ tick^[n] := by
    funext w
    rw [Function.comp_apply,height_eq,gradient_profile]
    rfl
  rw [he]
  exact measurePreserving_fst.comp ((tick_law a).iterate n)

theorem output_mean (a : Rate) (n : ℕ) (i : ℤ) :
    HasMean (process a) (fun w => height n w i)
      (i*slope a + n*(1/a.val-2)) := by
  have hs := (walk_mean a i).comp (height_gradients a n)
  apply (hs.add (vertical_mean a n)).congr _ rfl
  intro w
  rw [Function.comp_apply,height_eq,gradient_profile]
  rfl

end
end KPZ.Reference
