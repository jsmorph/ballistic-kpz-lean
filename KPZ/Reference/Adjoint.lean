module

public import KPZ.Reference.Evolution

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

def along (n : ℕ) (w : Lift) := (initial w,ascend n (initial w) (noise w))

def against (n : ℕ) (w : Lift) := (descend n (initial w) (noise w),initial w)

@[fun_prop] theorem measurable_along (n : ℕ) : Measurable (along n) := by unfold along; fun_prop
@[fun_prop] theorem measurable_against (n : ℕ) : Measurable (against n) := by unfold against; fun_prop

theorem reversal (n : ℕ) : along n = against n ∘ advance^[n] := by
  funext w
  rw [Function.comp_apply,along,against,reverse_path,forward_path]

theorem joint_law (a : Rate) (n : ℕ) :
    IdentDistrib (along n) (against n) (stationary a) (stationary a) := by
  have ha := (advance_law a).iterate n
  refine ⟨(measurable_along _).aemeasurable,(measurable_against _).aemeasurable,?_⟩
  rw [reversal,← Measure.map_map (measurable_against _) ha.measurable,ha.map_eq]

theorem adjoint (a : Rate) (n : ℕ) {f g : Row → ℝ} (hf : Measurable f) (hg : Measurable g) :
    (∫ w, f (initial w) * g (ascend n (initial w) (noise w)) ∂stationary a) =
      ∫ w, f (descend n (initial w) (noise w)) * g (initial w) ∂stationary a :=
  ((joint_law a n).comp ((hf.comp measurable_fst).mul (hg.comp measurable_snd))).integral_eq

def pin (w : Rows) : Rows := (fun i => w.1 i - w.1 0,fun i => w.2 i - w.1 0)

@[fun_prop] theorem measurable_pin : Measurable pin := by unfold pin; fun_prop

def anchored (w : State) : Lift := (w,0)

@[fun_prop] theorem measurable_anchored : Measurable anchored :=
  measurable_id.prodMk measurable_const

theorem descend_shift (n : ℕ) (x : Row) (c : ℝ) (z : Environment) (i : ℤ) :
    descend n (profile x c) z i = descend n (profile x 0) z i + c := by
  induction n generalizing i with
  | zero => simp [descend,profile]
  | succ n ih =>
    simp only [descend,down,reverse,ih,min_add_add_right]
    ring

theorem ascend_shift (n : ℕ) (x : Row) (c : ℝ) (z : Environment) (i : ℤ) :
    ascend n (profile x c) z i = ascend n (profile x 0) z i + c := by
  induction n generalizing i with
  | zero => simp [ascend,profile]
  | succ n ih =>
    simp only [ascend,up,forward,ih,max_add_add_right]
    ring

theorem pin_against (n : ℕ) (w : Lift) :
    pin (against n w) = pin (against n (anchored w.1)) := by
  ext i
  · simp only [pin,against,initial,noise,anchored,descend_shift n _ w.2,add_sub_add_right_eq_sub]
  simp only [pin,against,initial,noise,anchored,descend_shift n _ w.2,profile]
  ring

theorem iterate_state (n : ℕ) (w : Lift) : (advance^[n] w).1 = tick^[n] w.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg tick ih

theorem pin_law (a : Rate) (n : ℕ) :
    IdentDistrib (along n ∘ anchored) (pin ∘ against n ∘ anchored) (process a) (process a) := by
  have ht := (tick_law a).iterate n
  have he : along n ∘ anchored = (pin ∘ against n ∘ anchored) ∘ tick^[n] := by
    funext w
    rw [reversal]
    change against n (advance^[n] (anchored w)) =
      pin (against n (anchored (tick^[n] (anchored w).1)))
    rw [← iterate_state,← pin_against]
    simp only [pin,against,reverse_path]
    simp [initial,anchored]
  have hm := measurable_pin.comp ((measurable_against n).comp measurable_anchored)
  refine ⟨((measurable_along n).comp measurable_anchored).aemeasurable,hm.aemeasurable,?_⟩
  rw [he,← Measure.map_map hm ht.measurable,ht.map_eq]

end
end KPZ.Reference
