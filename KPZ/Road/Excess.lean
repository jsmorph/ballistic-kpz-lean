module

public import KPZ.Road.Bonus

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

namespace Route

variable (t : Route) {Λ n : ℕ} {p : Point} {ω : Inputs} {i j : ℤ}

def optimum (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :=
  v Λ*(tau Λ:ℝ)*n - gain Λ (Penalty.window ω.1 j n) (t.site ω j) (t.site ω (j+n))

def excess (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :=
  min 1 (t.charge Λ j n ω - t.optimum Λ j n ω)

theorem optimum_regular (Λ : ℕ) (j : ℤ) (n : ℕ) : Measurable (t.optimum Λ j n) := by
  have hp := (world_window Λ j n).comp (bits_law Λ)
  apply Measurable.sub measurable_const
  refine (finite_choice ((t.measurable j).prodMk (t.measurable (j+n))) ?_
    (g := fun xy ω => gain Λ (Penalty.window ω.1 j n) xy.1 xy.2)
    (fun xy => (measurable_gain _ _ _ _).comp hp.measurable)
    (fun xy => hp.integrable_comp_of_integrable (gain_integrable _ _ _ _))).1
  exact ((t.finite j).prod (t.finite (j+n))).subset
    (Set.range_subset_iff.mpr fun ω => ⟨Set.mem_range_self _,Set.mem_range_self _⟩)

theorem measurable_excess (Λ : ℕ) (j : ℤ) (n : ℕ) : Measurable (t.excess Λ j n) :=
  measurable_const.min ((t.charge_regular Λ j n).1.sub (t.optimum_regular Λ j n))

theorem excess_range (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :
    t.excess Λ j n ω ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (sub_nonneg.mpr (gain_cost_le Λ ω.1 _ (t.steps ω) j n)),min_le_left _ _⟩

theorem excess_integrable (Λ : ℕ) (j : ℤ) (n : ℕ) :
    Integrable (t.excess Λ j n) (inputs Λ) := by
  apply (integrable_const (1:ℝ)).mono' (t.measurable_excess Λ j n).aestronglyMeasurable
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (t.excess_range Λ j n ω).1]
  exact (t.excess_range Λ j n ω).2

theorem excess_le_defect (hΛ : 0 < Λ) (j : ℤ) (n : ℕ) :
    t.excess Λ j n ≤ᵐ[inputs Λ] t.defect Λ j n := by
  filter_upwards [(bits_law Λ).quasiMeasurePreserving.ae (potential_steps hΛ)] with ω hw
  obtain ⟨u,hu,_⟩ := travel_as_reward Λ ω.1 _ (t.steps ω) j n
  have hy : (t.site ω (j+n)-t.site ω j).natAbs ≤ n := by
    rw [← hu,add_sub_cancel_left]
    exact offset_bound u
  obtain ⟨v,hv,he⟩ := gain_attained Λ (Penalty.window ω.1 j n) hy
  have hm := potential_word hw (j,t.site ω j) v
  simp only [hv,he] at hm
  apply (min_le_right _ _).trans
  unfold defect mark optimum
  linarith

theorem integral_excess (hΛ : 0 < Λ) (j : ℤ) (n : ℕ) :
    (∫ ω, t.excess Λ j n ω ∂inputs Λ) ≤ t.budget Λ j n :=
  integral_mono_ae (t.excess_integrable _ _ _) (t.defect_regular _ _ _).2
    (t.excess_le_defect hΛ _ _)

def Avoids (p : Point) : Prop :=
  ∀ ω i, t.site (setBit p true ω) i = t.site ω i ∧ (i,t.site ω i) ≠ p

variable {t}

theorem Avoids.charge (h : t.Avoids p) (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :
    t.charge Λ j n (setBit p true ω) = t.charge Λ j n ω := by
  unfold Route.charge travel
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(h ω _).1,(h ω _).1,stepCost_setBit _ _ (h ω _).2]

theorem Avoids.optimum (h : t.Avoids p) (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :
    t.optimum Λ j n (setBit p true ω) ≤ t.optimum Λ j n ω := by
  unfold Route.optimum
  rw [(h ω _).1,(h ω _).1,sub_le_sub_iff_left]
  exact gain_mono (window_setBit p ω j n) _ _ _

theorem Avoids.excess (h : t.Avoids p) (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :
    t.excess Λ j n ω ≤ t.excess Λ j n (setBit p true ω) := by
  unfold Route.excess
  rw [h.charge]
  exact min_le_min le_rfl (sub_le_sub le_rfl (h.optimum _ _ _ _))

theorem bonus_excess {r : Route} (hΛ : 0 < Λ)
    (ha : t.Avoids (i,r.site ω i)) (hj : j ≤ i) (hj' : i < j+n)
    (h : ω.1 i (r.site ω i) = false)
    (hs : r.site ω j = t.site ω j) (he : r.site ω (j+n) = t.site ω (j+n))
    (hr : r.defect Λ j n ω ≤ 1/2) (ht : t.defect Λ j n ω ≤ 1/2)
    (hl : t.excess Λ j n ω ≤ t.defect Λ j n ω) :
    t.excess Λ j n ω + 1/2 ≤ t.excess Λ j n (setBit (i,r.site ω i) true ω) := by
  have hu := (gain_cost_le Λ (setBit (i,r.site ω i) true ω).1 _ (r.steps ω) j n)
  have hb := travel_bonus (X := r.site ω) hΛ hj hj' h
  conv_rhs => rw [excess,ha.charge,optimum,(ha ω _).1,(ha ω _).1,← hs,← he]
  apply le_min (by linarith)
  simp only [defect,mark,hs,he] at hr hl
  unfold charge at hr hl ⊢
  linarith

end Route

end
end KPZ.Road
