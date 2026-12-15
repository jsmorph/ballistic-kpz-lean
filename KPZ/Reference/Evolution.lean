module

public import KPZ.Reference.Chain

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

abbrev Lift := State × ℝ

def initial (w : Lift) := profile w.1.1 w.2
def noise (w : Lift) := w.1.2
def increase (w : State) := forward (profile w.1 0) (w.2 0) 0 - 2
def advance (w : Lift) : Lift := (tick w.1,w.2 + increase w.1)
def stationary (a : Rate) := (process a).prod (volume : Measure ℝ)

@[fun_prop] theorem measurable_initial : Measurable initial := by unfold initial; fun_prop
@[fun_prop] theorem measurable_noise : Measurable noise := by unfold noise; fun_prop
@[fun_prop] theorem measurable_increase : Measurable increase := by unfold increase; fun_prop

theorem advance_law (a : Rate) :
    MeasurePreserving advance (stationary a) (stationary a) :=
  (tick_law a).skew_product (g := fun w c => c + increase w)
    (measurable_snd.add (measurable_increase.comp measurable_fst))
    (ae_of_all _ fun _ => map_add_right_eq_self _ _)

def up (F E : Row) : Row := fun i => forward F E i - 2

def down (G E : Row) : Row := fun i => reverse G E i + 2

def ascend : ℕ → Row → Environment → Row
  | 0, F, _ => F
  | n+1, F, z => up (ascend n F z) (z n)

def descend : ℕ → Row → Environment → Row
  | 0, F, _ => F
  | n+1, F, z => down (descend n F z) (z (-(n:ℤ)-1))

@[fun_prop] theorem measurable_ascend {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → Row} {Z : Ω → Environment} (n : ℕ) (hF : Measurable F) (hZ : Measurable Z) :
    Measurable (fun w => ascend n (F w) (Z w)) := by
  induction n with
  | zero => exact hF
  | succ n ih => simp only [ascend]; unfold up; fun_prop

@[fun_prop] theorem measurable_descend {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → Row} {Z : Ω → Environment} (n : ℕ) (hF : Measurable F) (hZ : Measurable Z) :
    Measurable (fun w => descend n (F w) (Z w)) := by
  induction n with
  | zero => exact hF
  | succ n ih => simp only [descend]; unfold down; fun_prop

theorem before (w : Lift) : initial (advance w) = up (initial w) (noise w 0) := by
  have he := (height_pair w.1.1 (w.1.2 0) w.2).1
  funext i
  have h := congrFun he i
  simp only [initial,advance,up,noise,increase,tick_gradient,profile] at h ⊢
  linarith only [h]

theorem after (w : Lift) : down (initial (advance w)) (noise (advance w) (-1)) = initial w := by
  have hu := height_pair w.1.1 (w.1.2 0) w.2
  have he := hu.2
  rw [hu.1] at he
  rw [before]
  funext i
  change min (forward (initial w) (noise w 0) i - 2)
    (forward (initial w) (noise w 0) (i+1) - 2) - (tick w.1).2 (-1) (i+1) + 2 = _
  rw [tick_reverse,min_sub_sub_right]
  have hh := congrFun he i
  unfold reverse at hh
  unfold initial noise
  linarith only [hh]

theorem future (w : Lift) (n : ℕ) (i : ℤ) (hi : 0 ≤ i) :
    noise (advance^[n] w) i = noise w (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (tick _).2 i = _
    rw [tick_other _ (by omega)]
    exact (ih (i+1) (by omega)).trans (congrArg _ (by push_cast; ring))

theorem forward_path (w : Lift) (n : ℕ) :
    initial (advance^[n] w) = ascend n (initial w) (noise w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',before,future _ _ _ le_rfl,zero_add,ih,ascend]

theorem reverse_one (w : Lift) (n : ℕ) :
    descend (n+1) (initial (advance w)) (noise (advance w)) =
      descend n (initial w) (noise w) := by
  induction n with
  | zero => simpa [descend] using after w
  | succ n ih =>
    rw [descend,ih]
    conv_rhs => rw [descend]
    congr 1
    change (tick w.1).2 _ = _
    rw [tick_other _ (by omega)]
    exact congrArg _ (by push_cast; ring)

theorem reverse_path (w : Lift) (n : ℕ) :
    descend n (initial (advance^[n] w)) (noise (advance^[n] w)) = initial w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',reverse_one,ih]

end
end KPZ.Reference
