module

public import KPZ.Road.Rule

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

def direction (x y : ℤ) : Move := if y = x then .stay else if y < x then .left else .right

def stepCost (Λ : ℕ) (z : Environment) (j x y : ℤ) := cost Λ (j,x) (direction x y) z

def travel (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (j : ℤ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, stepCost Λ z (j+i) (X (j+i)) (X (j+i+1))

variable {Λ m n : ℕ} {x y : ℤ} {z : Environment} {f : Frame}

theorem direction_dest (h : |y-x| ≤ 1) : (direction x y).dest x = y := by
  rw [abs_le] at h
  unfold direction
  split_ifs <;> simp [Move.dest] <;> omega

theorem direction_move (x : ℤ) (a : Move) : direction x (a.dest x) = a := by
  cases a <;> simp [direction,Move.dest]

theorem stepCost_stay (Λ : ℕ) (z : Environment) (j x : ℤ) :
    stepCost Λ z j x x = cost Λ (j,x) .stay z := by simp [stepCost,direction]

theorem stepCost_jump (Λ : ℕ) (z : Environment) (j : ℤ) (h : y ≠ x) :
    stepCost Λ z j x y = cost Λ (j,x) .right z := by
  simp only [stepCost,direction,ite_eq_right h]
  split <;> rfl

theorem stepCost_translate (Λ : ℕ) (z : Environment) (a : Point) (j x y : ℤ) :
    stepCost Λ (translate a z) j x y = stepCost Λ z (j+a.1) (x+a.2) (y+a.2) := by
  have he : direction (x+a.2) (y+a.2) = direction x y := by simp [direction]
  rw [stepCost,stepCost,he]
  rfl

theorem stepCost_reflect (Λ : ℕ) (z : Environment) (j x y : ℤ) :
    stepCost Λ (reflect z) j x y = stepCost Λ z j (-x) (-y) := by
  by_cases h : y = x
  · subst y
    rw [stepCost_stay,stepCost_stay]
    rfl
  rw [stepCost_jump _ _ _ h,stepCost_jump _ _ _ (by simpa using h)]
  rfl

@[simp] theorem travel_zero (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (j : ℤ) :
    travel Λ z X j 0 = 0 := by simp [travel]

theorem travel_succ (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (j : ℤ) (n : ℕ) :
    travel Λ z X j (n+1) = travel Λ z X j n +
      stepCost Λ z (j+n) (X (j+n)) (X (j+n+1)) := by rw [travel,Finset.sum_range_succ,travel]

theorem travel_add (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (j : ℤ) (m n : ℕ) :
    travel Λ z X j (m+n) = travel Λ z X j m + travel Λ z X (j+m) n := by
  simp only [travel,Finset.sum_range_add,Nat.cast_add,← add_assoc]

theorem travel_step {j : ℤ} (hz : ∀ a d, potential Λ (advance a d) z - potential Λ a z ≤
    cost Λ a d z) (h : |y-x| ≤ 1) :
    potential Λ (j+1,y) z - potential Λ (j,x) z ≤ stepCost Λ z j x y := by
  simpa only [advance,direction_dest h,stepCost] using hz (j,x) (direction x y)

theorem travel_bound (X : ℤ → ℤ) (h : ∀ i, |X (i+1)-X i| ≤ 1)
    (hz : ∀ a d, potential Λ (advance a d) z - potential Λ a z ≤ cost Λ a d z)
    (j : ℤ) (n : ℕ) :
    potential Λ (j+n,X (j+n)) z - potential Λ (j,X j) z ≤ travel Λ z X j n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [travel_succ,Nat.cast_succ,← add_assoc]
    linarith [travel_step (j := j+n) hz (h (j+n))]

theorem finite_choice {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ : Measure X} {A : X → ι} (ha : Measurable A)
    (hf : (Set.range A).Finite) {g : ι → X → ℝ} (hm : ∀ i, Measurable (g i))
    (hi : ∀ i, Integrable (g i) μ) :
    Measurable (fun x => g (A x) x) ∧ Integrable (fun x => g (A x) x) μ := by
  classical
  let u := fun i => (A ⁻¹' {i}).indicator (g i)
  have he : (fun x => g (A x) x) = fun x => ∑ i ∈ hf.toFinset, u i x := by
    funext x
    rw [Finset.sum_eq_single_of_mem (A x) (hf.mem_toFinset.mpr (Set.mem_range_self _))]
    · simp [u]
    · intro i _ h
      exact Set.indicator_of_notMem (by simpa using h.symm : x ∉ A ⁻¹' {i}) _
  rw [he]
  have hs (i : ι) : MeasurableSet (A ⁻¹' {i}) := ha (measurableSet_singleton _)
  exact ⟨Finset.measurable_sum _ (fun i _ => (hm i).indicator (hs i)),
    integrable_finsetSum _ (fun i _ => (hi i).indicator (hs i))⟩

def Rule.chargeAt (r : Rule f) (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :=
  travel Λ ω.1 (r.site ω) j n

def Rule.mark (r : Rule f) (Λ : ℕ) (j : ℤ) (ω : Inputs) :=
  potential Λ (j,r.site ω j) ω.1

def Rule.defectAt (r : Rule f) (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :=
  r.chargeAt Λ j n ω - r.mark Λ (j+n) ω + r.mark Λ j ω

def Rule.mean (r : Rule f) (Λ : ℕ) :=
  ∫ ω, r.chargeAt Λ 0 f.layers ω ∂inputs Λ

theorem Rule.mark_regular (r : Rule f) (Λ : ℕ) (j : ℤ) :
    Measurable (r.mark Λ j) ∧ Integrable (r.mark Λ j) (inputs Λ) :=
  finite_choice (r.measurable j) (r.finite_sites j) (g := fun x ω => potential Λ (j,x) ω.1)
    (fun _ => (measurable_potential _ _).comp measurable_fst)
    (fun _ => (bits_law Λ).integrable_comp_of_integrable (integrable_potential _ _))

theorem Rule.step_regular (r : Rule f) (Λ : ℕ) (j : ℤ) :
    let q := fun ω => stepCost Λ ω.1 j (r.site ω j) (r.site ω (j+1))
    Measurable q ∧ Integrable q (inputs Λ) := by
  apply finite_choice ((r.measurable j).prodMk (r.measurable (j+1)))
    (g := fun xy ω => stepCost Λ ω.1 j xy.1 xy.2)
  · exact ((r.finite_sites j).prod (r.finite_sites (j+1))).subset
      (Set.range_subset_iff.mpr fun ω => ⟨Set.mem_range_self _,Set.mem_range_self _⟩)
  · exact fun _ => (measurable_cost _ _ _).comp measurable_fst
  · exact fun _ => (bits_law Λ).integrable_comp_of_integrable (integrable_cost _ _ _)

theorem Rule.charge_regular (r : Rule f) (Λ : ℕ) (j : ℤ) (n : ℕ) :
    Measurable (r.chargeAt Λ j n) ∧ Integrable (r.chargeAt Λ j n) (inputs Λ) :=
  ⟨Finset.measurable_sum (Finset.range n) fun i _ => (r.step_regular Λ (j+i)).1,
    integrable_finsetSum (Finset.range n) fun i _ => (r.step_regular Λ (j+i)).2⟩

theorem Rule.defect_regular (r : Rule f) (Λ : ℕ) (j : ℤ) (n : ℕ) :
    Measurable (r.defectAt Λ j n) ∧ Integrable (r.defectAt Λ j n) (inputs Λ) :=
  ⟨((r.charge_regular _ _ _).1.sub (r.mark_regular _ _).1).add (r.mark_regular _ _).1,
    ((r.charge_regular _ _ _).2.sub (r.mark_regular _ _).2).add (r.mark_regular _ _).2⟩

end
end KPZ.Road
