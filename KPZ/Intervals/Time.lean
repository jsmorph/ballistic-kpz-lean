module

public import KPZ.Intervals.Height

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium

variable {π : ProbabilityMeasure Profile}

def moveTime (d : ℝ) (z : Trajectory) : Trajectory := fun q => z (q.1+d,q.2+d)

@[fun_prop] theorem measurable_moveTime (d : ℝ) : Measurable (moveTime d) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem moveTime_law (hπ : StationarySlopes π) (d : ℝ) :
    MeasurePreserving (moveTime d) (joint hπ) (joint hπ) := by
  refine ⟨measurable_moveTime d,IsProjectiveLimit.unique ?_ (joint_limit hπ)⟩
  intro J
  let a := first (endpoints J)
  let f : Interval → Interval := fun q => (q.1+d,q.2+d)
  have ha : ∀ t ∈ endpoints (J.image f), a+d ≤ t := by
    apply endpoints_lower
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨add_le_add_left (first_le _ _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hi))) d,
      add_le_add_left (first_le _ _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hi))) d⟩
  have hm := J.measurable_restrict.comp (measurable_moveTime d)
  have hu : ∀ z w : Trajectory, (∀ q ∈ J.image f, z q = w q) →
      (J.restrict ∘ moveTime d) z = (J.restrict ∘ moveTime d) w :=
    fun _ _ he => funext fun q => he _ (Finset.mem_image_of_mem f q.property)
  rw [Measure.map_map J.measurable_restrict (measurable_moveTime d),joint_map hπ ha hm hu,
    jointMarginal,sampleLaw]
  have hp : MeasurePreserving (Prod.map id (timeShift d)) (initial π) (initial π) :=
    (MeasurePreserving.id _).prod (timeShift_law d)
  have hq : MeasurePreserving (J.restrict ∘ sample a) (initial π) (sampleLaw π a J) :=
    ⟨J.measurable_restrict.comp (measurable_sample _),rfl⟩
  exact (hq.comp hp).map_eq

theorem H_signed (hπ : StationarySlopes π) (a b : ℝ) :
    ∀ᵐ z ∂joint hπ, ∀ x, H b x z - H a x z =
      increase a b x z - increase b a x z - speed*(b-a) := by
  rcases le_total a b with h|h
  · filter_upwards [H_vertical hπ h,increase_zero hπ h] with z he h0
    exact fun x => by rw [he,h0,sub_zero]
  · filter_upwards [H_vertical hπ h,increase_zero hπ h] with z he h0
    intro x
    rw [h0,← neg_sub (H a x z),he]
    ring

theorem H_moveTime (hπ : StationarySlopes π) (d t : ℝ) :
    ∀ᵐ z ∂joint hπ, ∀ x, H t x (moveTime d z) = H (t+d) x z - H d 0 z := by
  filter_upwards [H_signed hπ d (t+d)] with z hz
  intro x
  have ht : H (t+d) 0 z - H d 0 z = level t (moveTime d z) - speed*t := by
    simpa only [level,increase,state,noise,moveTime,zero_add,add_sub_cancel_right] using hz 0
  have hx := H_from_origin (t+d) x z
  have he : state t (moveTime d z) = state (t+d) z := rfl
  rw [H,he]
  linarith

theorem increment_moveTime (hπ : StationarySlopes π) (d a b : ℝ) :
    ∀ᵐ z ∂joint hπ, ∀ x y, H b y (moveTime d z) - H a x (moveTime d z) =
      H (b+d) y z - H (a+d) x z := by
  filter_upwards [H_moveTime hπ d a,H_moveTime hπ d b] with z ha hb
  intro x y
  rw [ha,hb,sub_sub_sub_cancel_right]

end
end KPZ.Intervals
