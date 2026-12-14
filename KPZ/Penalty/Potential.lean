module

public import KPZ.Penalty.Average

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

/-- The additive correction at layer vertices, pinned at the origin. -/
def potential (Λ : ℕ) (a : Point) := Weak.regular (world Λ) (difference Λ 0 a)

variable {Λ : ℕ}

@[fun_prop] theorem measurable_potential (Λ : ℕ) (a : Point) : Measurable (potential Λ a) :=
  Weak.measurable_regular _ _

theorem integrable_potential (Λ : ℕ) (a : Point) : Integrable (potential Λ a) (world Λ) :=
  Weak.integrable_regular _ _

@[simp] theorem potential_zero (Λ : ℕ) (z : Environment) : potential Λ 0 z = 0 := by
  have he : difference Λ 0 0 = 0 := by funext n x; simp [difference]
  simp [potential,he,Weak.regular]

theorem potential_diff (Λ : ℕ) (a b : Point) :
    Weak.regular (world Λ) (difference Λ a b) =ᵐ[world Λ]
      fun z => potential Λ b z - potential Λ a z := by
  have h := (difference_bounded Λ 0 b).regular_sub (difference_bounded Λ 0 a)
  rw [show difference Λ 0 b - difference Λ 0 a = difference Λ a b by
    funext n z; simp only [difference,Pi.sub_apply]; ring] at h
  exact h

theorem potential_translate (Λ : ℕ) (a b : Point) :
    (fun z => potential Λ a (translate b z)) =ᵐ[world Λ]
      fun z => potential Λ (a+b) z - potential Λ b z := by
  have h := (difference_bounded Λ 0 a).regular_comp (translate_law Λ b)
    (translate b).measurableEmbedding (translate b).continuous
  rw [show (fun n z => difference Λ 0 a n (translate b z)) = difference Λ b (a+b) by
    funext n z; simp [difference,average_translate]] at h
  exact h.symm.trans (potential_diff Λ b (a+b))

theorem potential_reflect (Λ : ℕ) (a : Point) :
    (fun z => potential Λ a (reflect z)) =ᵐ[world Λ] potential Λ (mirror a) := by
  have h := (difference_bounded Λ 0 a).regular_comp (reflect_law Λ)
    reflect.measurableEmbedding reflect.continuous
  rw [show (fun n z => difference Λ 0 a n (reflect z)) = difference Λ 0 (mirror a) by
    funext n z; simp only [difference,average_reflect,show mirror 0 = 0 by simp [mirror]]] at h
  exact h.symm

theorem potential_step (hΛ : 0 < Λ) (a : Point) (d : Move) :
    ∀ᵐ z ∂world Λ, potential Λ (advance a d) z - potential Λ a z ≤ cost Λ a d z := by
  let b := advance a d
  have hc := Weak.Bounded.const (measurable_cost Λ a d) (integrable_cost Λ a d)
  have he := endError_bounded Λ b
  have h := (difference_bounded Λ a b).mono (hc.sub he) (difference_step Λ a d)
  filter_upwards [h,potential_diff Λ a b,hc.regular_sub he,
    Weak.regular_const (measurable_cost Λ a d) (integrable_cost Λ a d),
    he.zero (endError_limit hΛ b)] with z hz hdiff hsub hcost herr
  rw [hdiff,hsub,Pi.sub_apply,hcost,herr,Pi.zero_apply,sub_zero] at hz
  exact hz

theorem potential_steps (hΛ : 0 < Λ) :
    ∀ᵐ z ∂world Λ, ∀ a d, potential Λ (advance a d) z - potential Λ a z ≤ cost Λ a d z :=
  ae_all_iff.mpr fun a => ae_all_iff.mpr (potential_step hΛ a)

theorem potential_word {z : Environment}
    (hz : ∀ a d, potential Λ (advance a d) z - potential Λ a z ≤ cost Λ a d z)
    {n : ℕ} (a : Point) (w : Word n) :
    potential Λ (a.1+n,a.2+offset w) z - potential Λ a z ≤
      v Λ * (tau Λ:ℝ) * n - reward Λ (window z a.1 n) a.2 w := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have he := hz a (w 0)
    have ht := ih (advance a (w 0)) (Fin.tail w)
    simp only [advance,cost] at he ht
    rw [offset_succ,← add_assoc,← dest_zero,reward_succ,window_tail,
      show window z a.1 (n+1) 0 = z a.1 by simp [window],
      show a.1+↑(n+1) = a.1+1+n by omega,Nat.cast_succ]
    linarith

theorem potential_gain (hΛ : 0 < Λ) {n : ℕ} (a : Point) {y : ℤ}
    (hy : (y-a.2).natAbs ≤ n) :
    ∀ᵐ z ∂world Λ, potential Λ (a.1+n,y) z - potential Λ a z ≤
      v Λ * (tau Λ:ℝ) * n - gain Λ (window z a.1 n) a.2 y := by
  filter_upwards [potential_steps hΛ] with z hz
  obtain ⟨w,hw,he⟩ := gain_attained Λ (window z a.1 n) hy
  simpa only [hw,he] using potential_word hz a w

end
end KPZ.Penalty
