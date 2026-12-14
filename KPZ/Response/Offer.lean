module

public import KPZ.Response.Extended

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

structure Offer where
  left : WithBot ℝ
  right : WithBot ℝ

namespace Offer

def value (u : Offer) := max u.left u.right

def Active (u : Offer) := u.value ≠ ⊥

def Lower (u : Offer) := u.right ≤ u.left

instance (u : Offer) : Decidable u.Lower := inferInstanceAs (Decidable (u.right ≤ u.left))

def target (u : Offer) (x : ℤ) := if u.Lower then x-1 else x

def payoff (u : Offer) (x : ℤ) (H : ℤ → ℝ) : WithBot ℝ := u.value + ↑(H (u.target x))

def boost (u : Offer) : Offer := ⟨u.left + 1,u.right + 1⟩

def combine (u v : Offer) : Offer := ⟨max u.left v.left,max u.right v.right⟩

def vacancy (a b : WithBot ℝ) (x : ℤ) := if a < b then x-1 else x

def extra (a b : WithBot ℝ) (x : ℤ) (H : ℤ → ℝ) :=
  min a b + ↑(H (vacancy a b x))

def discard (u v : Offer) (x : ℤ) (H : ℤ → ℝ) : WithBot ℝ :=
  if u.Lower then
    if v.Lower then ⊥ else extra u.value v.value x H
  else
    if v.Lower then extra v.value u.value x H else ⊥

variable {u v : Offer} {x y : ℤ} {H : ℤ → ℝ}

theorem lower_value (h : u.Lower) : u.value = u.left := max_eq_left h

theorem upper_value (h : ¬u.Lower) : u.value = u.right := max_eq_right (le_of_not_ge h)

theorem payoff_lower (h : u.Lower) (x : ℤ) (H : ℤ → ℝ) :
    u.payoff x H = u.left + ↑(H (x-1)) := by simp [payoff,target,h,lower_value h]

theorem payoff_upper (h : ¬u.Lower) (x : ℤ) (H : ℤ → ℝ) :
    u.payoff x H = u.right + ↑(H x) := by simp [payoff,target,h,upper_value h]

theorem inactive (h : ¬u.Active) : u.left = ⊥ ∧ u.right = ⊥ := by
  simpa [Active,value] using h

theorem inactive_payoff (h : ¬u.Active) (x : ℤ) (H : ℤ → ℝ) :
    u.payoff x H = ⊥ := by simp [payoff,value,(inactive h).1,(inactive h).2]

theorem target_le (u : Offer) (x : ℤ) : x-1 ≤ u.target x ∧ u.target x ≤ x := by
  unfold target
  split <;> omega

theorem target_add (u : Offer) (x y : ℤ) : u.target (x+y) = u.target x+y := by
  unfold target
  split <;> omega

theorem target_sub (u : Offer) (x y : ℤ) : u.target (x-y) = u.target x-y := by
  unfold target
  split <;> omega

theorem boost_value (u : Offer) : u.boost.value = u.value + 1 :=
  max_add_add_right _ _ _

theorem boost_lower (u : Offer) : u.boost.Lower ↔ u.Lower := by
  unfold boost Lower
  simp only
  constructor
  · intro h
    by_contra! hu
    exact h.not_gt (WithBot.add_lt_add_right (by simp) hu)
  · intro h
    exact add_le_add_left h _

theorem boost_target (u : Offer) (x : ℤ) : u.boost.target x = u.target x := by
  simp [target,boost_lower]

theorem payoff_boost (u : Offer) (x : ℤ) (H : ℤ → ℝ) :
    u.boost.payoff x H = u.value + ↑(1 + H (u.target x)) := by
  rw [payoff,boost_value,boost_target,WithBot.coe_add,WithBot.coe_one,add_assoc]

theorem combine_comm (u v : Offer) : u.combine v = v.combine u := by
  simp only [combine,max_comm]

theorem discard_comm (u v : Offer) (x : ℤ) (H : ℤ → ℝ) :
    u.discard v x H = v.discard u x H := by
  by_cases hu : u.Lower <;> by_cases hv : v.Lower <;> simp [discard,hu,hv]

theorem combine_inactive (h : ¬u.Active) (v : Offer) : u.combine v = v := by
  simp [combine,(inactive h).1,(inactive h).2]

theorem discard_inactive (h : ¬u.Active) (v : Offer) (x : ℤ) (H : ℤ → ℝ) :
    u.discard v x H = ⊥ := by
  have he : u.value = ⊥ := not_ne_iff.mp h
  simp [discard,he,extra]

theorem combine_opposite (hu : u.Lower) (hv : ¬v.Lower) (x : ℤ) (H : ℤ → ℝ) :
    max (u.payoff x H) (v.payoff x H) =
      max ((u.combine v).payoff x H) (u.discard v x H) := by
  have h₁ : u.right ≤ u.left := hu
  have h₂ : v.left < v.right := lt_of_not_ge hv
  rw [payoff_lower hu,payoff_upper hv,discard,ite_eq_left hu,ite_eq_right hv,
    lower_value hu,upper_value hv,extra,vacancy]
  rcases lt_or_ge u.left v.right with he|he
  · have hn : ¬(u.combine v).Lower :=
      (lt_of_lt_of_le (max_lt he h₂) (le_max_right u.right v.right)).not_ge
    rw [payoff_upper hn,ite_eq_left he,min_eq_left he.le,max_comm]
    simp [combine,max_eq_right (h₁.trans he.le)]
  · have hn : (u.combine v).Lower :=
      (max_le h₁ he).trans (le_max_left u.left v.left)
    rw [payoff_lower hn,ite_eq_right he.not_gt,min_eq_right he]
    simp [combine,max_eq_left (h₂.le.trans he)]

theorem combine_payoff (u v : Offer) (x : ℤ) (H : ℤ → ℝ) :
    max (u.payoff x H) (v.payoff x H) =
      max ((u.combine v).payoff x H) (u.discard v x H) := by
  by_cases hu : u.Lower
  · by_cases hv : v.Lower
    · have hn : (u.combine v).Lower := max_le_max hu hv
      rw [payoff_lower hu,payoff_lower hv,payoff_lower hn,max_add_add_right]
      simp [discard,hu,hv,combine]
    · exact combine_opposite hu hv _ _
  · by_cases hv : v.Lower
    · rw [max_comm,combine_comm,discard_comm]
      exact combine_opposite hv hu _ _
    · have hn : ¬(u.combine v).Lower :=
        (max_lt_max (lt_of_not_ge hu) (lt_of_not_ge hv)).not_ge
      rw [payoff_upper hu,payoff_upper hv,payoff_upper hn,max_add_add_right]
      simp [discard,hu,hv,combine]

end Offer

end Response

end
end KPZ
