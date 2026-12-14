module

public import KPZ.Penalty.Defect

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Vertex

def arcPay (Λ : ℕ) (z : Environment) : Vertex → Vertex → ℝ
  | .site j x, .site _ _ => pay Λ (z j) x .stay
  | .site j x, .mid _ _ => pay Λ (z j) x .right
  | .mid _ _, _ => 0

def walkPay (Λ : ℕ) (z : Environment) : Vertex → List Vertex → ℝ
  | _, [] => 0
  | a, b::p => arcPay Λ z a b + walkPay Λ z b p

def Itinerary (a b : Vertex) (p : List Vertex) : Prop := ∃ Λ z r, Walk Λ z a b r p

variable {Λ : ℕ} {z : Environment} {a b d : Vertex} {r : ℝ} {p : List Vertex}

@[fun_prop] theorem measurable_arcPay (Λ : ℕ) (a b : Vertex) :
    Measurable (fun z => arcPay Λ z a b) := by
  cases a <;> cases b
  · exact (measurable_pay _ _ _).comp (measurable_pi_apply _)
  · exact (measurable_pay _ _ _).comp (measurable_pi_apply _)
  · exact measurable_const
  · exact measurable_const

@[fun_prop] theorem measurable_walkPay (Λ : ℕ) (a : Vertex) (p : List Vertex) :
    Measurable (fun z => walkPay Λ z a p) := by
  induction p generalizing a with
  | nil => exact measurable_const
  | cons b p ih => exact (measurable_arcPay _ _ _).add (ih b)

theorem Arc.pay_eq (h : Arc Λ z a b r) : arcPay Λ z a b = r := by cases h <;> rfl

theorem Arc.replace (h : Arc Λ z a b r) (L : ℕ) (Z : Environment) :
    Arc L Z a b (arcPay L Z a b) := by
  cases h with
  | stay j x => exact .stay j x
  | enter j x k hx => exact .enter j x k hx
  | leave j k x hx => exact .leave j k x hx

theorem Walk.pay_eq (h : Walk Λ z a b r p) : walkPay Λ z a p = r := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [walkPay,e.pay_eq,ih]

theorem Walk.replace (h : Walk Λ z a b r p) (L : ℕ) (Z : Environment) :
    Walk L Z a b (walkPay L Z a p) p := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (e.replace L Z) ih

theorem Walk.itinerary (h : Walk Λ z a b r p) : Itinerary a b p := ⟨Λ,z,r,h⟩

theorem Itinerary.realize (h : Itinerary a b p) (Λ : ℕ) (z : Environment) :
    Walk Λ z a b (walkPay Λ z a p) p := by
  obtain ⟨_,_,_,hh⟩ := h
  exact hh.replace _ _

theorem Walk.last (h : Walk Λ z a b r p) : b ∈ a::p := by
  induction h with
  | nil => exact List.mem_cons_self
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Walk.ordered (h : Walk Λ z a b r p) :
    (a::p).Pairwise (fun u v => u.height < v.height) := by
  induction h with
  | nil => simp
  | cons e t ih =>
    refine List.pairwise_cons.mpr ⟨fun u hu => ?_,ih⟩
    obtain ⟨_,_,_,_,_,_,h₁,_⟩ := t.split hu
    exact e.increasing.trans_le h₁.time

theorem Walk.length (h : Walk Λ z a b r p) : (p.length:ℤ) ≤ b.height-a.height := by
  induction h with
  | nil => simp
  | cons e _ ih =>
    have := e.increasing
    rw [List.length_cons,Nat.cast_succ]
    omega

theorem Arc.integer (h : Arc Λ z a b r) : ∃ q : ℤ, (q:ℝ) = r ∧ |q| ≤ Λ+1 := by
  cases h with
  | stay j x =>
    cases he : z j x
    · exact ⟨0,by simp [pay,he],by rw [abs_zero]; omega⟩
    · exact ⟨1,by simp [pay,he,Move.reward],by norm_num⟩
  | enter j x k hx =>
    cases he : z j x
    · exact ⟨-(Λ:ℤ),by simp [pay,he],by simp⟩
    · exact ⟨0,by simp [pay,he,Move.reward],by rw [abs_zero]; omega⟩
  | leave => exact ⟨0,by simp,by rw [abs_zero]; omega⟩

theorem Walk.integer (h : Walk Λ z a b r p) :
    ∃ q : ℤ, (q:ℝ) = r ∧ |q| ≤ (b.height-a.height)*(Λ+1) := by
  induction h with
  | nil => exact ⟨0,by simp,by simp⟩
  | @cons a d b r s p e _ ih =>
    obtain ⟨i,hi,hi'⟩ := e.integer
    obtain ⟨j,hj,hj'⟩ := ih
    refine ⟨i+j,by rw [Int.cast_add,hi,hj],?_⟩
    have he : 1 ≤ d.height-a.height := by have := e.increasing; omega
    have ht := mul_le_mul_of_nonneg_right he (by positivity : (0:ℤ) ≤ Λ+1)
    apply (abs_add_le _ _).trans
    linarith

theorem Walk.pay_bound (h : Walk Λ z a b r p) :
    |r| ≤ ((b.height:ℝ)-a.height)*(Λ+1) := by
  obtain ⟨i,rfl,hi⟩ := h.integer
  exact_mod_cast hi

theorem Walk.finite_rewards (Λ : ℕ) (z : Environment) (a b : Vertex) :
    {r | ∃ p, Walk Λ z a b r p}.Finite := by
  let M := (b.height-a.height)*(Λ+1)
  apply ((Set.finite_Icc (-M) M).image (fun i : ℤ => (i:ℝ))).subset
  rintro r ⟨p,hp⟩
  obtain ⟨i,rfl,hi⟩ := hp.integer
  exact ⟨i,abs_le.mp hi,rfl⟩

end
end KPZ.Penalty
