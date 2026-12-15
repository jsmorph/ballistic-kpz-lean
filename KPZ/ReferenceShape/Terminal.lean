module

public import KPZ.ReferenceShape.Witness
public import KPZ.Reference.Terminal
public import KPZ.Reference.Clock

@[expose] public section

namespace KPZ.ReferenceShape

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability
open Reference Set Comparison.Endpoint
open Response (walk)

variable {m : ℕ} {i j k : ℤ} {x y z r s d t u v : ℝ} {a b c : Rate}

def reflected (m : ℕ) (w : State) : Row :=
  Reference.gradient (Reference.height (m+1) (w.1,backEnv m w.2))

theorem reflected_law (m : ℕ) (a : Rate) :
    MeasurePreserving (reflected m) (process a) (iid (stepLaw a)) :=
  (height_gradients a (m+1)).comp ((MeasurePreserving.id _).prod (backEnv_law m))

theorem back_diff (m : ℕ) (w : State) (i : ℤ) :
    backValue m w i - backValue m w 0 =
    walk (-i) (reflected m w) - w.2 (-1) i + w.2 (-1) 0 := by
  have he := congrFun (profile_gradient (Reference.height (m+1) (w.1,backEnv m w.2))) (-i)
  unfold backValue reflected
  rw [neg_zero]
  unfold Reference.profile at he
  linarith only [he]

namespace Tilt

variable (T : Tilt m j)

theorem terminal_cell :
    Except (process T.rate) T.error (fun w => w.2 (-1) 0 ≤ T.budget ∧ ∀ i, 0 ≤ w.2 (-1) i) := by
  have hx : Except (expMeasure 1) T.error (fun x => x ≤ T.budget) := by
    have he : {x | ¬ x ≤ T.budget} = Ioi T.budget := by ext; simp
    rw [Comparison.Endpoint.Except,he,measureReal_def,expMeasure_one_Ioi T.budget_nonneg,
      ENNReal.toReal_ofReal (exp_pos _).le,error,exp_le_exp,neg_le_neg_iff,budget]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one T.pos.le
      (by linarith only [T.small]) (by norm_num)) (by positivity)
  have ht := hx.pull (measurePreserving_eval_infinitePi (fun _ : ℤ => expMeasure 1) 0)
  have hy := (ht.and (Comparison.Endpoint.Except.of_ae clock_nonneg)).mono (add_zero T.error).le
  exact hy.pull ((measurePreserving_eval_infinitePi (fun _ : ℤ => iid (expMeasure 1))
    (-1)).comp measurePreserving_snd)

theorem terminal :
    Except (process T.rate) (3*T.error) (fun w =>
      (∀ i : ℤ, 0 ≤ i → backValue m w i - backValue m w 0 ≤
        -i*slope (T.shifted (-1)) + 2*T.budget) ∧
      (∀ i : ℤ, i ≤ 0 → backValue m w i - backValue m w 0 ≤
        -i*slope (T.shifted 1) + 2*T.budget)) := by
  have hl := T.left_upper (a := T.rate) (b := T.shifted (-1)) (by simp only [shifted]; ring)
  have hr := T.right_upper (a := T.rate) (b := T.shifted 1) (by simp only [shifted]; ring)
  have h := T.terminal_cell.and ((hl.and hr).pull (reflected_law m T.rate))
  refine (h.mono (by linarith)).imp ?_
  rintro w ⟨⟨hc,hz⟩,hu,hv⟩
  constructor
  · intro i hi
    specialize hu (-i) (by omega)
    rw [Int.cast_neg] at hu
    rw [back_diff]
    linarith only [hu,hc,hz i]
  intro i hi
  specialize hv (-i) (by omega)
  rw [Int.cast_neg] at hv
  rw [back_diff]
  linarith only [hv,hc,hz i]

end Tilt

end
end KPZ.ReferenceShape
