module

public import KPZ.Penalty.World
public import KPZ.Penalty.Regular
public import KPZ.MeshSpeed

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def advance (a : Point) (d : Move) : Point := (a.1+1,d.dest a.2)

def cost (Λ : ℕ) (a : Point) (d : Move) (z : Environment) :=
  v Λ * (tau Λ:ℝ) - pay Λ (z a.1) a.2 d

/-- Minimum charge over paths with a free endpoint after `n` layers. -/
def freeCharge (Λ n : ℕ) (a : Point) (z : Environment) :=
  v Λ * (tau Λ:ℝ) * n - tilt Λ (window z a.1 n) a.2 0

def endError (Λ : ℕ) (a : Point) (n : ℕ) (z : Environment) :=
  freeCharge Λ (n+1) a z / (↑(n+1):ℝ)

variable {Λ n : ℕ}

@[fun_prop] theorem measurable_cost (Λ : ℕ) (a : Point) (d : Move) :
    Measurable (cost Λ a d) :=
  measurable_const.sub ((measurable_pay Λ a.2 d).comp (measurable_pi_apply a.1))

theorem cost_abs (Λ : ℕ) (a : Point) (d : Move) (z : Environment) :
    |cost Λ a d z| ≤ |v Λ * (tau Λ:ℝ)| + Λ + 1 := by
  apply (abs_sub _ _).trans
  obtain ⟨hb,ht⟩ := pay_bounds Λ (z a.1) a.2 d
  have he : |pay Λ (z a.1) a.2 d| ≤ Λ + (1:ℝ) := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) Λ]
  linarith

theorem integrable_cost (Λ : ℕ) (a : Point) (d : Move) :
    Integrable (cost Λ a d) (world Λ) := by
  refine (integrable_const (|v Λ * (tau Λ:ℝ)| + Λ + 1)).mono'
    (measurable_cost _ _ _).aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact cost_abs _ _ _ _

@[simp] theorem freeCharge_zero (Λ : ℕ) (a : Point) (z : Environment) : freeCharge Λ 0 a z = 0 :=
  by simp [freeCharge]

@[fun_prop] theorem measurable_freeCharge (Λ n : ℕ) (a : Point) :
    Measurable (freeCharge Λ n a) :=
  measurable_const.sub ((measurable_tilt Λ n a.2 0).comp (world_window Λ a.1 n).measurable)

theorem integrable_freeCharge (Λ n : ℕ) (a : Point) : Integrable (freeCharge Λ n a) (world Λ) :=
  (integrable_const _).sub ((world_window Λ a.1 n).integrable_comp_of_integrable
    (tilt_integrable _ _ _ _))

theorem freeCharge_translate (Λ n : ℕ) (a b : Point) (z : Environment) :
    freeCharge Λ n a (translate b z) = freeCharge Λ n (a+b) z := by
  simp only [freeCharge,window_translate,tilt_translate,Prod.fst_add,Prod.snd_add]

theorem freeCharge_reflect (Λ n : ℕ) (a : Point) (z : Environment) :
    freeCharge Λ n a (reflect z) = freeCharge Λ n (mirror a) z := by
  simp only [freeCharge,mirror,window_reflect,tilt_flip,neg_zero]

theorem freeCharge_extend (Λ n : ℕ) (a : Point) (d : Move) (z : Environment) :
    freeCharge Λ (n+1) a z ≤ cost Λ a d z + freeCharge Λ n (advance a d) z := by
  obtain ⟨u,hu⟩ := tilt_attained Λ (window z (a.1+1) n) (d.dest a.2) 0
  have h := reward_le_tilt Λ (window z a.1 (n+1)) a.2 0 (Fin.cons d u)
  rw [reward_succ,Fin.cons_zero,Fin.tail_cons,window_tail,
    show window z a.1 (n+1) 0 = z a.1 by simp [window]] at h
  simp only [zero_mul,add_zero] at h hu
  simp only [freeCharge,advance,cost,Nat.cast_succ]
  linarith

theorem endError_abs (Λ : ℕ) (a : Point) (n : ℕ) (z : Environment) :
    |endError Λ a n z| ≤ |v Λ * (tau Λ:ℝ)| + 1 := by
  have hb := tilt_bounds Λ (window z a.1 (n+1)) a.2 0
  have hn : 0 < (↑(n+1):ℝ) := by positivity
  rw [endError,freeCharge,abs_div,abs_of_pos hn,div_le_iff₀ hn,add_mul,one_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hn,abs_of_nonneg hb.1]
  exact add_le_add le_rfl (by simpa using hb.2)

theorem endError_bounded (Λ : ℕ) (a : Point) : Weak.Bounded (world Λ) (endError Λ a) := by
  have hi (n : ℕ) : Integrable (endError Λ a n) (world Λ) :=
    (integrable_freeCharge Λ (n+1) a).div_const _
  refine ⟨fun n => (measurable_freeCharge _ _ _).div_const _,hi,|v Λ * (tau Λ:ℝ)|+1,?_⟩
  intro n
  simpa using integral_mono (hi n).abs (integrable_const _) (endError_abs Λ a n)

theorem endError_limit (hΛ : 0 < Λ) (a : Point) :
    Tendsto (fun n => ∫ z, |endError Λ a n z| ∂world Λ) atTop (𝓝 0) := by
  have ht := tau_real_pos hΛ
  have hm := (mesh_speed hΛ 0).comp (tendsto_add_atTop_nat 1)
  rw [V_zero hΛ] at hm
  have hl := hm.const_mul (tau Λ:ℝ)
  rw [mul_zero] at hl
  apply hl.congr'
  refine Eventually.of_forall fun n => ?_
  have hw := (reindex_law Λ (n+1) (Equiv.addRight a.2)).comp (world_window Λ a.1 (n+1))
  have hc := integral_preserving hw
    (f := fun z => |tilt Λ z 0 0 / ((↑(n+1):ℝ)*(tau Λ:ℝ)) - v Λ|) (by fun_prop)
  simp only [Function.comp_apply,tilt_translate,zero_add] at hc
  simp only [Function.comp_apply]
  rw [← hc,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [endError,freeCharge,show ∀ t : ℝ, (v Λ * (tau Λ:ℝ) * (↑(n+1):ℝ) - t) / (↑(n+1):ℝ) =
    -(tau Λ:ℝ)*(t/((↑(n+1):ℝ)*(tau Λ:ℝ))-v Λ) by intro t; field_simp; ring]
  rw [abs_mul,abs_neg,abs_of_pos ht]

end
end KPZ.Penalty
