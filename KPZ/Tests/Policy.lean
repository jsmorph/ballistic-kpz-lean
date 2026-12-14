module

public import KPZ.Tests.Locality

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

structure Policy (c : Setup) (P T R : ℕ) where
  j : Inputs → ℤ
  q : Inputs → ℝ
  mj : Measurable j
  mq : Measurable q
  local_j : Uses (region c P T R) j
  local_q : Uses (region c P T R) q
  valid : ∀ ω, Feasible c P T R ω (j ω) (q ω)

variable {c : Setup} {P T R R' J : ℕ} {S : Set ℤ}

def select (ha : Allowed c P T R S) (h : ℝ) : Policy c P T R where
  j := chooseJ c P T R S h
  q := chooseQ c P T R S h
  mj := ha.measurable_j h
  mq := ha.measurable_q h
  local_j := chooseJ_uses _ _ _ _ _ _
  local_q := chooseQ_uses _ _ _ _ _ _
  valid := fun ω => (ha.chosen h ω).2

theorem select_eq (ha : Allowed c P T R S) (h : ℝ) (ω : Inputs) :
    h*(select ha h).j ω - (select ha h).q ω = value c P T R S h ω := by
  simp only [select,chooseQ,sub_sub_cancel]

theorem select_mem (ha : Allowed c P T R S) (h : ℝ) (ω : Inputs) :
    (select ha h).j ω ∈ S := (ha.chosen h ω).1

theorem region_mirror {x : Point} (h : x ∈ region c P T R) : mirror x ∈ region c P T R := by
  simp only [region,Set.mem_inter_iff,box,Setup.base_zero,Prod.fst_zero,Prod.snd_zero,
    sub_zero,Set.mem_ofPred_eq,mirror,abs_neg] at h ⊢
  exact h

theorem region_mono (hr : R ≤ R') : region c P T R ⊆ region c P T R' :=
  Set.inter_subset_inter (Set.Subset.refl _) (box_mono c.drift.le (by gcongr))

theorem flip_integral {F : Inputs → ℝ} (hm : Measurable F) (Λ : ℕ) :
    ∫ ω, F (flip ω) ∂inputs Λ = ∫ ω, F ω ∂inputs Λ := by
  rw [← integral_map (flip_law Λ).measurable.aemeasurable hm.aestronglyMeasurable,
    (flip_law Λ).map_eq]

namespace Policy

variable (a : Policy c P T R)

def reflect : Policy c P T R where
  j := fun ω => -a.j (flip ω)
  q := fun ω => a.q (flip ω)
  mj := (a.mj.comp (flip_law c.Λ).measurable).neg
  mq := a.mq.comp (flip_law c.Λ).measurable
  local_j := fun _ _ he => congrArg Neg.neg
    (a.local_j _ _ (fun p hp => (agree_flip _ _ _).mpr (he _ (region_mirror hp))))
  local_q := fun _ _ he => a.local_q _ _
    (fun p hp => (agree_flip _ _ _).mpr (he _ (region_mirror hp)))
  valid := fun ω => by simpa only [Road.flip_flip] using (a.valid (flip ω)).reflect

def enlarge (h : R ≤ R') : Policy c P T R' where
  j := a.j
  q := a.q
  mj := a.mj
  mq := a.mq
  local_j := a.local_j.mono (region_mono h)
  local_q := a.local_q.mono (region_mono h)
  valid := fun ω => (a.valid ω).mono h

def meanJ := ∫ ω, (a.j ω:ℝ) ∂inputs c.Λ
def meanQ := ∫ ω, a.q ω ∂inputs c.Λ

theorem slab_j : Uses (slab c P T) a.j := a.local_j.mono Set.inter_subset_left
theorem slab_q : Uses (slab c P T) a.q := a.local_q.mono Set.inter_subset_left

theorem mj_real : Measurable (fun ω => (a.j ω:ℝ)) :=
  (measurable_of_countable (fun x : ℤ => (x:ℝ))).comp a.mj

theorem bounded_j (ω : Inputs) : |(a.j ω:ℝ)| ≤ R*T := (a.valid ω).displacement

theorem bounded_q : ∃ D : ℝ, 0 ≤ D ∧ ∀ ω, |a.q ω| ≤ D := by
  obtain ⟨D,hD,hd⟩ := Feasible.cost_bound c P T R
  exact ⟨D,hD,fun ω => hd _ _ _ (a.valid ω)⟩

theorem integrable_j : Integrable (fun ω => (a.j ω:ℝ)) (inputs c.Λ) :=
  (integrable_const ((R:ℝ)*T)).mono' a.mj_real.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact a.bounded_j ω)

theorem integrable_q : Integrable a.q (inputs c.Λ) := by
  obtain ⟨D,_,hd⟩ := a.bounded_q
  exact (integrable_const D).mono' a.mq.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hd ω)

theorem meanJ_le : |a.meanJ| ≤ R*T :=
  (abs_integral_le_integral_abs).trans ((integral_mono a.integrable_j.abs
    (integrable_const _) a.bounded_j).trans_eq (by simp))

theorem reflect_j : a.reflect.meanJ = -a.meanJ := by
  simp only [meanJ,reflect,Int.cast_neg,integral_neg,flip_integral a.mj_real]

theorem reflect_q : a.reflect.meanQ = a.meanQ := flip_integral a.mq _

theorem mean_score (h : ℝ) :
    ∫ ω, h*a.j ω - a.q ω ∂inputs c.Λ = h*a.meanJ-a.meanQ := by
  rw [integral_sub (a.integrable_j.const_mul h) a.integrable_q,integral_const_mul]
  rfl

end Policy

theorem Allowed.integrable (ha : Allowed c P T R S) (h : ℝ) :
    Integrable (value c P T R S h) (inputs c.Λ) := by
  change Integrable (fun ω => value c P T R S h ω) _
  simp_rw [← select_eq ha]
  exact ((select ha h).integrable_j.const_mul _).sub (select ha h).integrable_q

theorem select_mean (ha : Allowed c P T R S) (h : ℝ) :
    ∫ ω, value c P T R S h ω ∂inputs c.Λ = h*(select ha h).meanJ-(select ha h).meanQ := by
  simp_rw [← select_eq ha]
  exact (select ha h).mean_score h

end
end KPZ.Tests
