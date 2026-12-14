module

public import KPZ.Road.Repeat

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

/-- Measurable integer-layer paths with a finite set of possible sites at each layer. -/
structure Route where
  site : Inputs → ℤ → ℤ
  measurable : ∀ j, Measurable (fun ω => site ω j)
  finite : ∀ j, (Set.range (fun ω => site ω j)).Finite
  steps : ∀ ω j, |site ω (j+1) - site ω j| ≤ 1

namespace Route

variable (r : Route) {Λ : ℕ} {f : Frame}

def charge (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :=
  travel Λ ω.1 (r.site ω) j n

def mark (Λ : ℕ) (j : ℤ) (ω : Inputs) :=
  potential Λ (j,r.site ω j) ω.1

def defect (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :=
  r.charge Λ j n ω - r.mark Λ (j+n) ω + r.mark Λ j ω

def budget (Λ : ℕ) (j : ℤ) (n : ℕ) :=
  ∫ ω, r.defect Λ j n ω ∂inputs Λ

theorem mark_regular (Λ : ℕ) (j : ℤ) :
    Measurable (r.mark Λ j) ∧ Integrable (r.mark Λ j) (inputs Λ) :=
  finite_choice (r.measurable j) (r.finite j) (g := fun x ω => potential Λ (j,x) ω.1)
    (fun _ => (measurable_potential _ _).comp measurable_fst)
    (fun _ => (bits_law Λ).integrable_comp_of_integrable (integrable_potential _ _))

theorem step_regular (Λ : ℕ) (j : ℤ) :
    let q := fun ω => stepCost Λ ω.1 j (r.site ω j) (r.site ω (j+1))
    Measurable q ∧ Integrable q (inputs Λ) := by
  apply finite_choice ((r.measurable j).prodMk (r.measurable (j+1)))
    (g := fun xy ω => stepCost Λ ω.1 j xy.1 xy.2)
  · exact ((r.finite j).prod (r.finite (j+1))).subset
      (Set.range_subset_iff.mpr fun ω => ⟨Set.mem_range_self _,Set.mem_range_self _⟩)
  · exact fun _ => (measurable_cost _ _ _).comp measurable_fst
  · exact fun _ => (bits_law Λ).integrable_comp_of_integrable (integrable_cost _ _ _)

theorem charge_regular (Λ : ℕ) (j : ℤ) (n : ℕ) :
    Measurable (r.charge Λ j n) ∧ Integrable (r.charge Λ j n) (inputs Λ) :=
  ⟨Finset.measurable_sum (Finset.range n) fun i _ => (r.step_regular Λ (j+i)).1,
    integrable_finsetSum (Finset.range n) fun i _ => (r.step_regular Λ (j+i)).2⟩

theorem defect_regular (Λ : ℕ) (j : ℤ) (n : ℕ) :
    Measurable (r.defect Λ j n) ∧ Integrable (r.defect Λ j n) (inputs Λ) :=
  ⟨((r.charge_regular _ _ _).1.sub (r.mark_regular _ _).1).add (r.mark_regular _ _).1,
    ((r.charge_regular _ _ _).2.sub (r.mark_regular _ _).2).add (r.mark_regular _ _).2⟩

theorem defect_nonneg (hΛ : 0 < Λ) (j : ℤ) (n : ℕ) :
    ∀ᵐ ω ∂inputs Λ, 0 ≤ r.defect Λ j n ω := by
  filter_upwards [(bits_law Λ).quasiMeasurePreserving.ae (potential_steps hΛ)] with ω hw
  rw [defect,mark,mark,charge]
  linarith [travel_bound (r.site ω) (r.steps ω) hw j n]

theorem budget_nonneg (hΛ : 0 < Λ) (j : ℤ) (n : ℕ) : 0 ≤ r.budget Λ j n :=
  integral_nonneg_of_ae (r.defect_nonneg hΛ j n)

def Fits (f : Frame) (j : ℤ) (n : ℕ) : Prop :=
  (∀ ω i, j ≤ i → i ≤ j+n → |(r.site ω i:ℝ)-f.slope*i| ≤ f.radius) ∧
  (∀ ω ω' i, j ≤ i → i < j+n → (∀ p, f.Support i p → Agree ω ω' p) →
    r.site ω i = r.site ω' i ∧ r.site ω (i+1) = r.site ω' (i+1))

def piece {j : ℤ} {n : ℕ} (h : r.Fits f j n) : Piece f j n where
  site := r.site
  measurable i _ _ := r.measurable i
  steps ω i _ _ := r.steps ω i
  tracks := h.1
  locality := h.2

end Route

variable {f : Frame} {Λ : ℕ}

def Rule.atPoint (r : Rule f) (a : Point) : Route where
  site ω j := r.site (shift a ω) (j-a.1) + a.2
  measurable j := ((r.measurable _).comp (shift_law 0 a).measurable).add_const _
  finite j := ((r.finite_sites (j-a.1)).image (· + a.2)).subset
    (Set.range_subset_iff.mpr fun ω => ⟨_,Set.mem_range_self (shift a ω),rfl⟩)
  steps ω j := by
    rw [add_sub_add_right_eq_sub,show j+1-a.1 = j-a.1+1 by omega]
    exact r.steps _ _

theorem Rule.atPoint_charge (r : Rule f) (a : Point) (Λ : ℕ) (j : ℤ) (n : ℕ) (ω : Inputs) :
    (r.atPoint a).charge Λ j n ω = r.chargeAt Λ (j-a.1) n (shift a ω) := by
  unfold Route.charge chargeAt travel
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (shift a ω).1 = translate a ω.1 by rfl,stepCost_translate]
  simp only [atPoint,show j-a.1+i+a.1 = j+i by omega,
    show j+↑i-a.1 = j-a.1+i by omega,show j+i+1-a.1 = j-a.1+i+1 by omega]

theorem Rule.atPoint_mark (r : Rule f) (a : Point) (Λ : ℕ) (j : ℤ) :
    ∀ᵐ ω ∂inputs Λ, (r.atPoint a).mark Λ j ω =
      r.mark Λ (j-a.1) (shift a ω) + potential Λ a ω.1 := by
  have h : ∀ᵐ z ∂world Λ, ∀ p : Point,
      potential Λ p (translate a z) = potential Λ (p+a) z - potential Λ a z :=
    ae_all_iff.mpr fun p => potential_translate Λ p _
  filter_upwards [(bits_law Λ).quasiMeasurePreserving.ae h] with ω hw
  simp only [mark,Route.mark,atPoint,show (shift a ω).1 = translate a ω.1 by rfl,hw,
    sub_add_cancel]
  congr 2
  simp

theorem Rule.atPoint_defect (r : Rule f) (a : Point) (Λ : ℕ) (j : ℤ) (n : ℕ) :
    (r.atPoint a).defect Λ j n =ᵐ[inputs Λ] fun ω => r.defectAt Λ (j-a.1) n (shift a ω) := by
  filter_upwards [r.atPoint_mark a Λ j,r.atPoint_mark a Λ (j+n)] with ω hj hn
  rw [Route.defect,defectAt,r.atPoint_charge,hj,hn,show j+n-a.1 = j-a.1+n by omega]
  ring

theorem Rule.atPoint_budget (r : Rule f) (a : Point) (hΛ : 0 < Λ) (j : ℤ) (k : ℕ) :
    (r.atPoint a).budget Λ j (k*f.layers) = k * r.mean Λ := by
  rw [Route.budget,integral_congr_ae (r.atPoint_defect _ _ _ _),
    integral_preserving (shift_law Λ a) (r.defect_regular _ _ _).1,r.integral_defect_multiple hΛ]

end
end KPZ.Road
