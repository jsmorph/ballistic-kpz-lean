module

public import KPZ.Road.Price

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

/-- A finite road on the layers `j` through `j+n`. -/
structure Piece (f : Frame) (j : ℤ) (n : ℕ) where
  site : Inputs → ℤ → ℤ
  measurable : ∀ i, j ≤ i → i ≤ j+n → Measurable (fun ω => site ω i)
  steps : ∀ ω i, j ≤ i → i < j+n → |site ω (i+1) - site ω i| ≤ 1
  tracks : ∀ ω i, j ≤ i → i ≤ j+n → |(site ω i:ℝ) - f.slope*i| ≤ f.radius
  locality : ∀ ω ω' i, j ≤ i → i < j+n → (∀ p, f.Support i p → Agree ω ω' p) →
    site ω i = site ω' i ∧ site ω (i+1) = site ω' (i+1)

namespace Piece

variable {f : Frame} {j : ℤ} {m n : ℕ}

def chargeAt (p : Piece f j n) (Λ : ℕ) (ω : Inputs) := travel Λ ω.1 (p.site ω) j n

def mean (p : Piece f j n) (Λ : ℕ) := ∫ ω, p.chargeAt Λ ω ∂inputs Λ

theorem finite_sites (p : Piece f j n) {i : ℤ} (hi : j ≤ i) (hi' : i ≤ j+n) :
    (Set.range (fun ω => p.site ω i)).Finite := by
  apply (Set.finite_Icc ⌈f.slope*i-f.radius⌉ ⌊f.slope*i+f.radius⌋).subset
  rintro _ ⟨ω,rfl⟩
  rw [Set.mem_Icc,Int.ceil_le,Int.le_floor]
  have h := abs_le.mp (p.tracks ω i hi hi')
  constructor <;> linarith

theorem step_regular (p : Piece f j n) (Λ : ℕ) {i : ℤ} (hi : j ≤ i) (hi' : i < j+n) :
    let q := fun ω => stepCost Λ ω.1 i (p.site ω i) (p.site ω (i+1))
    Measurable q ∧ Integrable q (inputs Λ) := by
  apply finite_choice ((p.measurable i hi hi'.le).prodMk (p.measurable (i+1) (by omega) (by omega)))
    (g := fun xy ω => stepCost Λ ω.1 i xy.1 xy.2)
  · exact ((p.finite_sites hi hi'.le).prod (p.finite_sites (i := i+1) (by omega) (by omega))).subset
      (Set.range_subset_iff.mpr fun ω => ⟨Set.mem_range_self _,Set.mem_range_self _⟩)
  · exact fun _ => (measurable_cost _ _ _).comp measurable_fst
  · exact fun _ => (bits_law Λ).integrable_comp_of_integrable (integrable_cost _ _ _)

theorem integrable (p : Piece f j n) (Λ : ℕ) : Integrable (p.chargeAt Λ) (inputs Λ) := by
  unfold chargeAt travel
  refine integrable_finsetSum _ fun i hi => ?_
  have := Finset.mem_range.mp hi
  exact (p.step_regular Λ (i := j+i) (by omega) (by omega)).2

def join (p : Piece f j m) (q : Piece f (j+m) n)
    (he : ∀ ω, p.site ω (j+m) = q.site ω (j+m)) : Piece f j (m+n) where
  site ω i := if i ≤ j+m then p.site ω i else q.site ω i
  measurable i hi hi' := by
    by_cases h : i ≤ j+m
    · simp only [h,↓reduceIte]
      exact p.measurable _ hi h
    simp only [h,↓reduceIte]
    exact q.measurable _ (by omega) (by omega)
  steps ω i hi hi' := by
    split_ifs with h h' h'
    · exact p.steps _ _ hi (by omega)
    · omega
    · rw [show i = j+m by omega,he]
      exact q.steps _ _ le_rfl (by omega)
    · exact q.steps _ _ (by omega) (by omega)
  tracks ω i hi hi' := by
    split
    · exact p.tracks _ _ hi (by omega)
    · exact q.tracks _ _ (by omega) (by omega)
  locality ω ω' i hi hi' h := by
    by_cases hl : i < j+m
    · simpa only [hl.le,show i+1 ≤ j+m by omega,↓reduceIte] using p.locality ω ω' i hi hl h
    have hr := q.locality ω ω' i (by omega) (by omega) h
    simp only [show ¬i+1 ≤ j+m by omega,↓reduceIte]
    refine ⟨?_,hr.2⟩
    split
    · rw [show i = j+m by omega,he,he]
      exact (show i = j+m by omega) ▸ hr.1
    exact hr.1

variable (p : Piece f j m) (q : Piece f (j+m) n)
  (he : ∀ ω, p.site ω (j+m) = q.site ω (j+m))

theorem join_left (ω : Inputs) {i : ℤ} (hi : i ≤ j+m) :
    (p.join q he).site ω i = p.site ω i := by simp [join,hi]

theorem join_right (ω : Inputs) {i : ℤ} (hi : j+m ≤ i) :
    (p.join q he).site ω i = q.site ω i := by
  rcases hi.eq_or_lt with rfl|ht
  · simp [join,he]
  simp [join,not_le.mpr ht]

theorem charge_join (Λ : ℕ) (ω : Inputs) :
    (p.join q he).chargeAt Λ ω = p.chargeAt Λ ω + q.chargeAt Λ ω := by
  simp only [chargeAt,travel_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [p.join_left q he _ (by omega),p.join_left q he _ (by omega)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [p.join_right q he _ (by omega),p.join_right q he _ (by omega)]

theorem mean_join (Λ : ℕ) :
    (p.join q he).mean Λ = p.mean Λ + q.mean Λ := by
  unfold mean
  simp only [charge_join]
  exact integral_add (p.integrable Λ) (q.integrable Λ)

end Piece

end
end KPZ.Road
