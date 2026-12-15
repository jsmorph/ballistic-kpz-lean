module

public import KPZ.RoadLower.Calm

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

variable {S U : Finset Point} {A B' : Set Inputs}

def Rises (S : Finset Point) (A : Set Inputs) :=
  ∀ ω η, (∀ p ∈ S, bit p ω ≤ bit p η) → ω ∈ A → η ∈ A

theorem Rises.enlarge (h : Rises S A) (hs : S ⊆ U) : Rises U A :=
  fun ω η he => h ω η fun p hp => he p (hs hp)

theorem Rises.inter (h : Rises S A) (g : Rises U B') : Rises (S ∪ U) (A ∩ B') := by
  intro ω η he hm
  exact ⟨h.enlarge Finset.subset_union_left ω η he hm.1,
    g.enlarge Finset.subset_union_right ω η he hm.2⟩

def values (S : Finset Point) (ω : Inputs) : S → Bool := fun p => bit p.val ω

@[fun_prop] theorem values_measurable (S : Finset Point) : Measurable (values S) :=
  Measurable.of_eval fun p => measurable_bit p.val

theorem values_uses (S : Finset Point) : Local.Uses (S : Set Point) (values S) :=
  fun _ _ h => funext fun p => (h _ p.property).1

theorem Rises.preimage (h : Rises S A) :
    values S ⁻¹' (values S '' A) = A := by
  ext ω
  constructor
  · rintro ⟨η,hη,he⟩
    exact h η ω (fun p hp => (congrFun he ⟨p,hp⟩).le) hη
  exact fun hω => ⟨ω,hω,rfl⟩

theorem Rises.measurable (h : Rises S A) : MeasurableSet A := by
  rw [← h.preimage]
  exact MeasurableSet.of_discrete.preimage (values_measurable S)

theorem Rises.independent (h : Rises S A) (g : Rises U B') (hd : Disjoint S U) (Λ : ℕ) :
    (inputs Λ).real (A ∩ B') = (inputs Λ).real A * (inputs Λ).real B' := by
  have hi := (values_uses S).independent (values_uses U) (values_measurable _) (values_measurable _)
    (by simpa using hd) Λ
  have he := hi.measure_inter_preimage_eq_mul (values S '' A) (values U '' B')
    MeasurableSet.of_discrete MeasurableSet.of_discrete
  rw [h.preimage,g.preimage] at he
  rw [Measure.real,he,ENNReal.toReal_mul,Measure.real,Measure.real]

theorem strip_mem {p : Point} : p ∈ strip D h n ↔ h ≤ p.1 ∧ p.1 < h+n ∧ p.2 ∈ D := by
  simp [strip,and_assoc]

theorem strip_disjoint {E : Box} (he : h+n ≤ l) :
    Disjoint (strip D h n) (strip E l m) := by
  apply Finset.disjoint_left.mpr
  intro p hp hp'
  exact (strip_mem.mp hp).2.1.not_ge (he.trans (strip_mem.mp hp').1)

theorem strip_disjoint_of_space {E : Box} (he : Disjoint D E) :
    Disjoint (strip D h n) (strip E l m) :=
  Finset.disjoint_left.mpr fun _ hp hp' => Finset.disjoint_left.mp he
    (strip_mem.mp hp).2.2 (strip_mem.mp hp').2.2


def BoundedLeg (Λ : ℕ) (D : Box) (h : ℤ) (n : ℕ) (x y : ℤ) (a b : ℝ) : Set Inputs :=
  {ω | ∃ X : ℤ → ℤ, Paid D ω.1 X h n ∧ X h = x ∧ X (h+n) = y ∧
    travel Λ ω.1 X h n ≤ a ∧ ∀ i j : ℕ, i ≤ j → j ≤ n → segment Λ ω.1 X h i j ≤ b}

theorem leg_mono {E : Box} (hs : D ⊆ E) (ha : a ≤ p) (hb : b ≤ q) :
    BoundedLeg Λ D h n x y a b ⊆ BoundedLeg Λ E h n x y p q := by
  rintro ω ⟨X,hX,hx,hy,ht,hb'⟩
  exact ⟨X,fun i hi hj => ⟨hs (hX i hi hj).1,(hX i hi hj).2⟩,
    hx,hy,ht.trans ha,fun i j hi hj => (hb' i j hi hj).trans hb⟩

theorem step_mono (Λ : ℕ) {Z' : Environment} (he : Z h x ≤ Z' h x) (y : ℤ) :
    stepCost Λ Z' h x y ≤ stepCost Λ Z h x y := by
  unfold stepCost Penalty.cost
  apply sub_le_sub_left
  dsimp only
  by_cases hb : Z h x
  · simp [pay,hb,Bool.le_iff_imp.mp he hb]
  cases direction x y <;> cases h' : Z' h x <;> simp [pay,hb,h',Move.reward]

theorem travel_mono {Z' : Environment}
    (he : ∀ i, h ≤ i → i < h+n → Z i (X i) ≤ Z' i (X i)) (Λ : ℕ) :
    travel Λ Z' X h n ≤ travel Λ Z X h n := by
  apply Finset.sum_le_sum
  intro i hi
  have := Finset.mem_range.mp hi
  exact step_mono Λ (he _ (by omega) (by omega)) _

theorem leg_rises (Λ : ℕ) (D : Box) (h : ℤ) (n : ℕ) (x y : ℤ) (a b : ℝ) :
    Rises (strip D h n) (BoundedLeg Λ D h n x y a b) := by
  rintro ω η he ⟨X,hX,hx,hy,ht,hq⟩
  have h₀ (i) (hi : h ≤ i) (hi' : i < h+n) : ω.1 i (X i) ≤ η.1 i (X i) :=
    he (i,X i) (strip_mem.mpr ⟨hi,hi',(hX i hi hi').1⟩)
  refine ⟨X,?_,hx,hy,(travel_mono h₀ _).trans ht,?_⟩
  · intro i hi hi'
    obtain ⟨h₁,h₂,h₃⟩ := hX i hi hi'
    exact ⟨h₁,h₂,h₃.imp_left (Bool.le_iff_imp.mp (h₀ i hi hi'))⟩
  intro i j hij hj
  exact le_trans (travel_mono (X := X) (Z := ω.1)
    (fun u hu hu' => h₀ u (by omega) (by omega)) _) (hq i j hij hj)

end
end KPZ.RoadLower
