module

public import KPZ.RoadLower.MarkMoment
public import KPZ.Local.Region

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

open ProbabilityTheory
variable {ω η : Inputs}

def view (D : Box) (h : ℤ) (m : ℕ) (ω : Inputs) :=
  sample D (Penalty.window ω.1 h m)

theorem measurable_view (D : Box) (h : ℤ) (m : ℕ) : Measurable (view D h m) :=
  (measurable_sample _ _).comp (((world_window 1 h m).comp (Road.bits_law 1)).measurable)

theorem view_law (Λ : ℕ) (D : Box) (h : ℤ) (m : ℕ) (f : Bits D m → ℝ≥0∞) :
    (∫⁻ ω, f (view D h m ω) ∂inputs Λ) =
      ∫⁻ B, f (sample D B) ∂Penalty.law Λ m :=
  ((world_window Λ h m).comp (Road.bits_law Λ)).lintegral_comp
    (f := fun B => f (sample D B)) ((Measurable.of_discrete (f := f)).comp (measurable_sample _ _))

theorem view_eq (he : ∀ p : Point, h ≤ p.1 → p.1 < h+m → Agree ω η p) (D : Box) :
    view D h m ω = view D h m η := by
  funext i x
  exact (he (h+i.val,x.val) (by simp) (by simp)).1

def routeSum (Λ m r : ℕ) (D : Box) (θ c : ℝ) (w : ℤ) :
    ℕ → ℤ → ℤ → Inputs → ℝ≥0∞
  | 0, h, d, ω => tailMark Λ θ w d (view D h r ω)
  | k+1, h, d, ω => mark Λ θ c w d (view D h m ω) *
      ∑' e : ℤ, factor (-(c/3*gap d e))*routeSum Λ m r D θ c w k (h+m) e ω

theorem routeSum_measurable (Λ m r : ℕ) (D : Box) (θ c : ℝ) (w : ℤ)
    (k : ℕ) (h d : ℤ) : Measurable (routeSum Λ m r D θ c w k h d) := by
  induction k generalizing h d with
  | zero =>
    exact (Measurable.of_discrete (f := tailMark Λ θ w d)).comp (measurable_view D h r)
  | succ k ih =>
    apply Measurable.mul
    · exact (Measurable.of_discrete (f := mark Λ θ c w d)).comp (measurable_view D h m)
    exact Measurable.tsum fun e => (ih (h+m) e).const_mul _

theorem routeSum_uses (Λ m r : ℕ) (D : Box) (θ c : ℝ) (w : ℤ)
    (k : ℕ) (h d : ℤ) : Local.Uses {p | h ≤ p.1} (routeSum Λ m r D θ c w k h d) := by
  induction k generalizing h d with
  | zero =>
    intro ω η he
    simp only [routeSum,view_eq (m := r) (fun p hp _ => he p hp) D]
  | succ k ih =>
    intro ω η he
    simp only [routeSum,view_eq (m := m) (fun p hp _ => he p hp) D]
    exact congrArg _ (tsum_congr fun e => congrArg _ (ih (h+m) e ω η
      (fun p hp => he p (show h ≤ p.1 from le_trans (show h ≤ h+m by omega) hp))))


theorem routeSum_step (Λ m r : ℕ) (D : Box) (θ c : ℝ) (w : ℤ)
    (k : ℕ) (h d : ℤ) :
    (∫⁻ ω, routeSum Λ m r D θ c w (k+1) h d ω ∂inputs Λ) =
      (∫⁻ B, mark Λ θ c w d (sample D B) ∂Penalty.law Λ m) *
        ∑' e : ℤ, factor (-(c/3*gap d e)) *
          ∫⁻ ω, routeSum Λ m r D θ c w k (h+m) e ω ∂inputs Λ := by
  let f := fun ω => mark Λ θ c w d (view D h m ω)
  let g := fun ω => ∑' e : ℤ, factor (-(c/3*gap d e)) *
    routeSum Λ m r D θ c w k (h+m) e ω
  have hf : Measurable f :=
    (Measurable.of_discrete (f := mark Λ θ c w d)).comp (measurable_view D h m)
  have hh := routeSum_measurable Λ m r D θ c w k (h+m)
  have hg : Measurable g := Measurable.tsum fun e => (hh e).const_mul _
  have hu : Local.Uses {p | p.1 < h+m} f := by
    intro ω η he
    exact congrArg (mark Λ θ c w d) (view_eq (fun p _ hp => he p hp) D)
  have hv : Local.Uses {p | h+m ≤ p.1} g := by
    intro ω η he
    exact tsum_congr fun e => congrArg _ (routeSum_uses Λ m r D θ c w k (h+m) e ω η he)
  have hi := hu.independent hv hf hg (Set.disjoint_left.mpr fun p hl hr => (show h+m ≤ p.1 from hr).not_gt hl) Λ
  refine (lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf hg hi).trans ?_
  unfold f g
  rw [view_law,lintegral_tsum (fun e => ((hh e).const_mul _).aemeasurable)]
  exact congrArg _ (tsum_congr fun e => lintegral_const_mul _ (hh e))

theorem PanelBound.route (H : PanelBound Λ m r w θ c C)
    (D : Box) (k : ℕ) (h d : ℤ) :
    (∫⁻ ω, routeSum Λ m r D θ c w k h d ω ∂inputs Λ) ≤
      factor (C + k*(C+PressureBlocks.mass (c/3))) := by
  induction k generalizing h d with
  | zero =>
    simp only [routeSum,Nat.cast_zero,zero_mul,add_zero]
    rw [view_law]
    exact H.last _ _
  | succ k ih =>
    rw [routeSum_step]
    apply (mul_le_mul_left (H.full D d) _).trans
    have hc := H.decay
    let b := C + k*(C+PressureBlocks.mass (c/3))
    have he := row_sum (b := b) d (show 0 < c/3 by positivity)
      (f := fun e => factor (-(c/3*gap d e)) *
        ∫⁻ ω, routeSum Λ m r D θ c w k (h+m) e ω ∂inputs Λ) (by
        intro e
        apply (mul_le_mul_right (ih _ e) _).trans
        rw [← factor_add]
        exact factor_mono (by unfold gap b; linarith))
    apply (mul_le_mul_right he _).trans
    rw [← factor_add,Nat.cast_succ]
    exact factor_mono (by unfold b; linarith)


def partition (Λ m r : ℕ) (D : Box) (θ c : ℝ) (w : ℤ) (k : ℕ) (h : ℤ) (ω : Inputs) :=
  ∑' d : ℤ, factor (-gap 0 d)*routeSum Λ m r D θ c w k h d ω

@[fun_prop] theorem partition_measurable (Λ m r : ℕ) (D : Box) (θ c : ℝ) (w : ℤ)
    (k : ℕ) (h : ℤ) : Measurable (partition Λ m r D θ c w k h) :=
  Measurable.tsum fun d => (routeSum_measurable Λ m r D θ c w k h d).const_mul _

theorem PanelBound.partition (H : PanelBound Λ m r w θ c C)
    (D : Box) (k : ℕ) (h : ℤ) :
    (∫⁻ ω, RoadLower.partition Λ m r D θ c w k h ω ∂inputs Λ) ≤
      factor (C+k*(C+PressureBlocks.mass (c/3))+PressureBlocks.mass 1) := by
  unfold RoadLower.partition
  rw [lintegral_tsum (fun d =>
    ((routeSum_measurable Λ m r D θ c w k h d).const_mul _).aemeasurable)]
  apply row_sum 0 zero_lt_one
  intro d
  rw [lintegral_const_mul _ (routeSum_measurable _ _ _ _ _ _ _ _ _ _)]
  apply (mul_le_mul_right (H.route D k h d) _).trans
  rw [← factor_add]
  exact factor_mono (by unfold gap;linarith)

end
end KPZ.RoadLower
