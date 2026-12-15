module

public import KPZ.ClockPath.Solution
public import Mathlib.Probability.Process.Adapted

@[expose] public section

namespace KPZ.ClockPath

open Intervals MeasureTheory Filter Topology
open scoped NNReal Classical
noncomputable section

open Response.Coordinates in
private theorem read_until {x y : ClockPath.Sample} {q : ℝ} {B : Box}
    (h : ∀ i ∈ B, ∀ u ≤ q.toNNReal, x i u = y i u) :
    reconstruct x (0,q) B = reconstruct y (0,q) B := by
  change read (binsOf x) 0 q B = read (binsOf y) 0 q B
  unfold Response.Coordinates.read
  split
  · unfold Response.Coordinates.sequence
    congr 2
    funext i
    unfold Response.Coordinates.unit
    congr 1
    funext n
    congr 2
    funext j
    rw [piece,piece]
    split
    next hj =>
      have hs := ((date_mono _ n).monotone (Nat.le_succ j.val)).trans hj.2
      refine congrArg (atom B) (funext fun k => ?_)
      exact congrArg₂ Nat.sub (h _ k.property _ (Real.toNNReal_mono hj.2))
        (h _ k.property _ (Real.toNNReal_mono hs))
    · rfl
  · rfl

private theorem history_congr {ξ η : Timeline} {t : ℝ} {q : ℚ} {B : Box}
    (hq : t < (q : ℝ)) (h : ∀ p : ℚ, p ≤ q → ξ (0,p) B = η (0,p) B) :
    history t ξ B = history t η B := by
  have he : (fun w => 0 < t ∧ Settles t ξ B w) = fun w => 0 < t ∧ Settles t η B w := by
    funext w
    apply propext
    constructor <;> rintro ⟨ht,p,hp,hw⟩ <;>
      refine ⟨ht,min p q,by rw [Rat.cast_min]; exact lt_min hp hq,fun r hr => ?_⟩
    · rw [← h _ (le_min_iff.mp hr.2).2, hw r ⟨hr.1,(le_min_iff.mp hr.2).1⟩]
    · rw [h _ (le_min_iff.mp hr.2).2, hw r ⟨hr.1,(le_min_iff.mp hr.2).1⟩]
  exact congrArg (fun f : History → Prop => if h : ∃ w, f w then h.choose else []) he

def stopped (x : Sample) (t : ℝ≥0) : Sample := fun i u => x i (min u t)

theorem history_stopped {x : Sample}
    (hr : ∀ i t, ∀ᶠ u in 𝓝[>] t, x i u = x i t) (t : ℝ) :
    history t (reconstruct (stopped x t.toNNReal)) = history t (reconstruct x) := by
  rcases le_or_gt t 0 with ht|ht
  · rw [history_zero ht,history_zero ht]
  funext B
  have h : ∀ᶠ u in 𝓝[>] t.toNNReal, ∀ i ∈ B, x i u = x i t.toNNReal :=
    (eventually_all_finset B).mpr fun i _ => hr i _
  obtain ⟨b,hb,he⟩ := (nhdsGT_basis t.toNNReal).mem_iff.mp h
  obtain ⟨q,hq,hqb⟩ := exists_rat_btwn ((Real.toNNReal_lt_iff_lt_coe ht.le).mp hb)
  refine history_congr hq fun p hp => read_until fun i hi u hu => ?_
  rcases le_or_gt u t.toNNReal with hle|hlt
  · rw [stopped,min_eq_left hle]
  have hub : u < b := (hu.trans (Real.toNNReal_mono (Rat.cast_le.mpr hp))).trans_lt
    ((Real.toNNReal_lt_iff_lt_coe (ht.trans hq).le).mpr hqb)
  rw [stopped,min_eq_right hlt.le]
  exact (he ⟨hlt,hub⟩ i hi).symm

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {N : ℤ → ℝ≥0 → Ω → ℕ}

def adaptedSolution (N : ℤ → ℝ≥0 → Ω → ℕ) (i : ℤ) (t : ℝ) (ω : Ω) :=
  H i t (reconstruct (stopped (sample N ω) t.toNNReal))

namespace PoissonFamily

theorem stronglyMeasurable_vector (h : PoissonFamily N P) (t : ℝ≥0) :
    StronglyMeasurable (fun ω i => N i t ω) :=
  (Measurable.of_eval fun i => h.measurable i t).stronglyMeasurable

def filtration (h : PoissonFamily N P) : Filtration ℝ≥0 m :=
  Filtration.natural (fun t ω i => N i t ω) h.stronglyMeasurable_vector

variable (h : PoissonFamily N P)
include h

theorem adapted : Adapted h.filtration (fun t ω i => adaptedSolution N i t ω) := by
  have hc : Adapted h.filtration (fun t ω i => N i t ω) :=
    (Filtration.stronglyAdapted_natural h.stronglyMeasurable_vector).adapted
  intro t
  let : MeasurableSpace Ω := h.filtration t
  have hs : Measurable (fun ω => stopped (sample N ω) (t:ℝ).toNNReal) := by
    rw [Real.toNNReal_coe]
    exact Measurable.of_eval fun i => Measurable.of_eval fun u =>
      (measurable_pi_apply i).comp (hc.measurable_le (min_le_right u t))
  exact Measurable.of_eval fun i =>
    ((measurable_height i).comp ((measurable_history t).comp measurable_reconstruct)).comp hs

theorem adapted_eq : paths (adaptedSolution N) =ᵐ[P] paths (solution N) := by
  filter_upwards [h.right] with ω hr
  funext i t
  exact congrArg (height i) (history_stopped (x := sample N ω) hr t)

theorem adapted_solves [IsProbabilityMeasure P] : Evolves N (adaptedSolution N) P := by
  filter_upwards [h.unique_solution_ae,h.adapted_eq] with ω hu he using (hu _).mpr he

end PoissonFamily

end
end KPZ.ClockPath
