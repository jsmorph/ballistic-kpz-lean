module

public import KPZ.Flat.Continuity
public import KPZ.Drift.Cameron

@[expose] public section

namespace KPZ.Flat

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Set

variable {σ : LineLaw} {P Q : FieldLaw} {τ : Time} {F : Passage}
variable {ι : Type} [Fintype ι] {z d : ι → ℝ}

namespace Tents

def value (a r d x : ℝ) := d / r * max (r - |x-a|) 0

def pinned (a r d : ℝ) :=
  Drift.segment (a-r) a (d/r) + Drift.segment a (a+r) (-(d/r))

theorem value_self {r : ℝ} (hr : 0 < r) (a d : ℝ) : value a r d a = d := by
  simp only [value,sub_self,abs_zero,sub_zero,max_eq_left hr.le,div_mul_cancel₀ d hr.ne']

theorem value_off {a r x : ℝ} (h : r ≤ |x-a|) (d : ℝ) : value a r d x = 0 := by
  simp [value,max_eq_right (sub_nonpos.mpr h)]

theorem value_le {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (a x : ℝ) : value a r d x ≤ d := by
  apply (mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (abs_nonneg (x-a))) hr.le)
    (div_nonneg hd hr.le)).trans
  rw [div_mul_cancel₀ d hr.ne']

private theorem clip (a x : ℝ) {r : ℝ} (hr : 0 < r) :
    min (max x (a-r)) a - min (max x a) (a+r) + r = max (r - |x-a|) 0 := by
  rcases le_total x a with h|h
  · rw [abs_of_nonpos (by linarith : x-a ≤ 0)]
    grind
  · rw [abs_of_nonneg (by linarith : 0 ≤ x-a)]
    grind

theorem pinned_apply (a x d : ℝ) {r : ℝ} (hr : 0 < r) :
    pinned a r d x = value a r d x - value a r d 0 := by
  simp only [pinned,ContinuousMap.add_apply,segment_apply,value,← clip _ _ hr]
  ring

private theorem shift (h : Brownian.Law σ 2) {a b : ℝ} (hab : a < b) (p : ℝ)
    {R : Line → Prop} (he : ∀ᵐ f ∂(σ : Measure Line), R f) :
    ∀ᵐ f ∂(σ : Measure Line), R (f + Drift.segment a b p) := by
  have hm : QuasiMeasurePreserving (fun f => f + Drift.segment a b p)
      (σ : Measure Line) σ := by
    refine ⟨(show Measurable (fun f : Line => f + Drift.segment a b p) by fun_prop).aemeasurable,?_⟩
    rw [cameron h (by norm_num) hab p]
    exact withDensity_absolutelyContinuous _ _
  exact hm.ae he

omit [Fintype ι] in
theorem many (h : Brownian.Law σ 2) (z d : ι → ℝ) {r : ℝ} (hr : 0 < r)
    {R : Line → Prop} (he : ∀ᵐ f ∂(σ : Measure Line), R f) (s : Finset ι) :
    ∀ᵐ f ∂(σ : Measure Line), R (f + ∑ i ∈ s, pinned (z i) r (d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | @insert i s hi ih =>
    have h₁ := shift h (lt_add_of_pos_right (z i) hr) (-(d i/r)) ih
    have h₂ := shift h (sub_lt_self (z i) hr) (d i/r) h₁
    simpa only [Finset.sum_insert hi,pinned,add_assoc] using h₂


def perturbation (z d : ι → ℝ) (n : ℕ) :=
  ∑ i, pinned (z i) (scale n) (n + d i)

def offset (z d : ι → ℝ) (n : ℕ) :=
  (n:ℝ) - ∑ i, value (z i) (scale n) (n + d i) 0

def peaks (z d : ι → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i, value (z i) (scale n) (n + d i) x

theorem centered (z d : ι → ℝ) (n : ℕ) (x : ℝ) :
    perturbation z d n x - offset z d n = peaks z d n x - n := by
  simp only [perturbation,offset,peaks,ContinuousMap.sum_apply,pinned_apply _ _ _ (scale_pos n),
    Finset.sum_sub_distrib]
  ring

def Separated (z : ι → ℝ) (n : ℕ) :=
  ∀ i j, i ≠ j → 2 * scale n ≤ |z i - z j|

theorem separated (hz : Function.Injective z) : ∀ᶠ n in atTop, Separated z n := by
  have ht := scale_limit.const_mul 2
  rw [mul_zero] at ht
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ hn => (hn h).elim
  exact (ht.eventually_le_const (abs_pos.mpr (sub_ne_zero.mpr (hz.ne h)))).mono fun _ hn _ => hn

theorem local_value {n : ℕ} {x : ℝ} {i : ι} (h : Separated z n)
    (hx : |x-z i| < scale n) (d : ι → ℝ) :
    peaks z d n x = value (z i) (scale n) (n + d i) x := by
  classical
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ hj
  apply value_off
  have hh := abs_sub_le (z j) x (z i)
  rw [abs_sub_comm (z j) x] at hh
  linarith [h j i hj]

theorem outside {n : ℕ} {x : ℝ} (hx : ∀ i, scale n ≤ |x-z i|) (d : ι → ℝ) :
    peaks z d n x = 0 :=
  Finset.sum_eq_zero fun i _ => value_off (hx i) _

theorem choose_inputs (h : Brownian.Law σ 2) (hs : ∀ᵐ f ∂(σ : Measure Line), Sublinear f)
    (z d : ι → ℝ) {R : Line → Prop} (he : ∀ᵐ f ∂(σ : Measure Line), R f) :
    ∃ f : ℕ → Line, ∀ n, NearZero (scale n) (f n) ∧
      Sublinear (f n + perturbation z d n) ∧ R (f n + perturbation z d n) := by
  have ht (n : ℕ) := small_ball h hs
    (many h z (fun i => n + d i) (scale_pos n) (hs.and he) Finset.univ) (scale_pos n)
  choose f hf hn using ht
  exact ⟨f,fun n => ⟨hn n,hf n⟩⟩

end Tents

end
end KPZ.Flat
