module

public import KPZ.Trials.Attachment
public import KPZ.Lower.Pair
public import KPZ.Realize.Choice
public import KPZ.Realize.Uniform

@[expose] public section

namespace KPZ.Trials

open MeasureTheory Filter Set Penalty Road Local Junction Tests Activation
open scoped Classical
noncomputable section

variable {c : Setup} {J P T D R r t k m : ℕ} {ω : Inputs} {x y z : Point} {a b u v : ℝ}

variable {F : Filter ℕ} {C : ℕ → Setup} {p : ℝ}

def window (c : Setup) (P : ℕ) (x y : Point) : Set Point :=
  {p | (x.1-nodeRadius P)*c.f.layers ≤ p.1 ∧ p.1 ≤ (y.1+nodeRadius P)*c.f.layers}

def miss (c : Setup) (P R : ℕ) (a : ℝ) (x y : Point) :=
  shift (c.base x) ⁻¹' {ω | ¬Travel c P ω 0 (finish (Lower.span x y) (y.2-x.2))
    (a*Lower.span x y) (c.square 0 (R*Lower.span x y))}

theorem miss_event (c : Setup) (P R : ℕ) (a : ℝ) (ht : x.1 ≤ y.1) :
    Event (window c P x y) (miss c P R a x y) := by
  refine ⟨((measurableSet_setOfPred.mpr (Realize.measurable_travel _ _ _ _ _ _)).compl.preimage
    (shift_law c.Λ (c.base x)).measurable),?_⟩
  intro ω η he
  apply congrArg Not
  apply Realize.travel_uses
  intro p hp
  apply (agree_shift _ _ _ _).mpr
  apply he
  have h : (Lower.span x y:ℤ) = y.1-x.1 := by unfold Lower.span; omega
  have hs := hp.1
  simp only [slab,mem_ofPred_eq,h,sub_mul] at hs
  simp only [window,mem_ofPred_eq,Setup.base,Prod.fst_add,add_mul,sub_mul]
  omega

theorem travel_of_not_miss (ht : x.1 ≤ y.1) (h : ω ∉ miss c P R a x y) :
    Travel c P ω x y (a*Lower.span x y) (c.square x (R*Lower.span x y)) := by
  have hm : Travel c P (shift (c.base x) ω) 0 (finish (Lower.span x y) (y.2-x.2)) (a*Lower.span x y)
      (c.square 0 (R*Lower.span x y)) := of_not_not h
  have he : finish (Lower.span x y) (y.2-x.2) + x = y := by
    ext <;> simp [finish,Lower.span]; omega
  simpa only [he] using hm.move

def Legs (c : Setup) (P R : ℕ) (a b p : ℝ) (t : ℕ) :=
  ∀ x y : Point, t ≤ Lower.span x y → |(y.2:ℝ)-x.2| ≤ b*Lower.span x y →
    (inputs c.Λ).real (miss c P R a x y) ≤ p

theorem legs [F.NeBot] (hs : Spacing J P) (hb : 0 ≤ b) (hi : Realize.Interior F C P b) :
    ∃ R : ℕ, ∃ a > (0:ℝ), ∀ p > (0:ℝ), ∃ t : ℕ, ∀ᶠ n in F, Legs (C n) P R a b p t := by
  obtain ⟨R,a,ha,hu⟩ := Realize.compact_velocity hs hb hi
  refine ⟨R,a,ha,fun p hp => ?_⟩
  obtain ⟨u,hu',v,hv,hs'⟩ := mem_prod_iff.mp (hu p hp)
  obtain ⟨t,ht⟩ := mem_atTop_sets.mp hu'
  refine ⟨t,mem_of_superset hv fun n hn x y hxy hh => ?_⟩
  have h := hs' (show (Lower.span x y,n) ∈ u ×ˢ v from ⟨ht _ hxy,hn⟩)
  have hm := (measurableSet_setOfPred.mpr (Realize.measurable_travel (C n) P (Lower.span x y)
    (y.2-x.2) (a*Lower.span x y) ((C n).square 0 (R*Lower.span x y)))).compl
  apply ((shift_law (C n).Λ ((C n).base x)).measureReal_preimage hm.nullMeasurableSet).le.trans
  exact h _ (by simpa using hh)

theorem window_left (c : Setup) (h : y.1 + nodeRadius P < z.1 - (savingRadius P T:ℤ)) :
    Disjoint (support c P T z) (window c P x y) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have h₁ := (abs_le.mp hp.1).1
  have h₂ := hq.2
  have h₃ := mul_lt_mul_of_pos_right h (Int.ofNat_lt.mpr c.layers)
  simp only [Setup.base,add_mul,sub_mul] at h₁ h₂ h₃
  omega

theorem window_right (c : Setup) (h : z.1 + savingRadius P T < x.1 - (nodeRadius P:ℤ)) :
    Disjoint (support c P T z) (window c P x y) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have h₁ := (abs_le.mp hp.1).2
  have h₂ := hq.1
  have h₃ := mul_lt_mul_of_pos_right h (Int.ofNat_lt.mpr c.layers)
  simp only [Setup.base,add_mul,sub_mul] at h₁ h₂ h₃
  omega

end
end KPZ.Trials
