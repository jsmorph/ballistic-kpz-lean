module

public import KPZ.Road.Travel

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Vertex

def before : Vertex → ℤ
  | .site j _ => j
  | .mid j _ => j

def after : Vertex → ℤ
  | .site j _ => j
  | .mid j _ => j+1

def Through (X : ℤ → ℤ) : Vertex → Prop
  | .site j x => X j = x
  | .mid j x => (X j = x ∧ X (j+1) = x+1) ∨ (X j = x+1 ∧ X (j+1) = x)

def Along (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (u v : Vertex) (q : ℝ) : Prop :=
  ∃ s p, Walk Λ z u v s p ∧ charge Λ u v s = q ∧ ∀ w ∈ u::p, Through X w

def overhead (Λ : ℕ) : Vertex → ℝ
  | .site _ _ => 0
  | .mid _ _ => Penalty.v Λ * (tau Λ:ℝ) / 2

/-- Charge from layer j to an occurrence, including a possible last half step. -/
def toVertex (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (j : ℤ) (v : Vertex) :=
  travel Λ z X j (after v-j).toNat - overhead Λ v

variable {Λ : ℕ} {z : Environment} {X : ℤ → ℤ} {u v w : Vertex} {j k : ℤ} {q r : ℝ}

theorem Through.unique (hu : Through X u) (hv : Through X v) (he : u.height = v.height) :
    u = v := by
  cases u <;> cases v <;> simp only [Through,Vertex.height] at hu hv he <;>
    grind

theorem Along.nil (Λ : ℕ) (z : Environment) (h : Through X u) : Along Λ z X u u 0 :=
  ⟨0,[],.nil _,by simp [charge,duration],by simpa using h⟩

theorem Along.arc (e : Arc Λ z u v r) (hu : Through X u) (hv : Through X v) :
    Along Λ z X u v (charge Λ u v r) := by
  refine ⟨_,_,.cons e (.nil _),by simp,?_⟩
  simp [hu,hv]

theorem Along.append (h : Along Λ z X u v q) (h' : Along Λ z X v w r) :
    Along Λ z X u w (q+r) := by
  obtain ⟨s,p,hp,rfl,hp'⟩ := h
  obtain ⟨t,l,hl,rfl,hl'⟩ := h'
  refine ⟨s+t,p++l,hp.append hl,charge_append _ _ _ _ _ _,fun y hy => ?_⟩
  rcases List.mem_cons.mp hy with rfl|hy
  · exact hp' _ List.mem_cons_self
  rcases List.mem_append.mp hy with hy|hy
  · exact hp' _ (List.mem_cons_of_mem _ hy)
  · exact hl' _ (List.mem_cons_of_mem _ hy)

theorem Along.bound (h : Along Λ z X u v q)
    (hz : ∀ a d, potential Λ (advance a d) z - potential Λ a z ≤ cost Λ a d z) :
    correction Λ v z - correction Λ u z ≤ q := by
  obtain ⟨s,p,hp,rfl,_⟩ := h
  have he := hp.defect_nonneg hz
  unfold defect at he
  linarith

theorem Through.exit (hu : Through X u) (Λ : ℕ) (z : Environment) :
    Along Λ z X u (.site (after u) (X (after u))) (overhead Λ u) := by
  cases u with
  | site j x =>
    have hx : X j = x := hu
    subst x
    exact Along.nil _ _ (show Through X (.site j (X j)) from rfl)
  | mid j x =>
    have h : X (j+1) = x ∨ X (j+1) = x+1 := by simp only [Through] at hu; tauto
    have hw := Along.arc (Arc.leave (Λ := Λ) (z := z) j x (X (j+1)) h) hu
      (show Through X (.site (j+1) (X (j+1))) from rfl)
    rw [show charge Λ (.mid j x) (.site (j+1) (X (j+1))) 0 = overhead Λ (.mid j x) by
      simp only [charge,duration,Vertex.height,overhead,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
        Int.cast_one]; ring] at hw
    exact hw

theorem Through.enter (hu : Through X u) (Λ : ℕ) (z : Environment) :
    Along Λ z X (.site (before u) (X (before u))) u
      (travel Λ z X (before u) (after u-before u).toNat - overhead Λ u) := by
  cases u with
  | site j x =>
    have hx : X j = x := hu
    subst x
    simpa [before,after,overhead] using Along.nil Λ z (show Through X (.site j (X j)) from rfl)
  | mid j x =>
    have hh := hu
    simp only [Through] at hh
    have h : X j = x ∨ X j = x+1 := by tauto
    have hne : X (j+1) ≠ X j := by omega
    have hw := Along.arc (Arc.enter (Λ := Λ) (z := z) j (X j) x h)
      (show Through X (.site j (X j)) from rfl) hu
    rw [show charge Λ (.site j (X j)) (.mid j x) (pay Λ (z j) (X j) .right) =
          travel Λ z X j 1 - overhead Λ (.mid j x) by
      simp only [charge,duration,Vertex.height,overhead,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
        Int.cast_one,travel,Finset.sum_range_one,Nat.cast_zero,add_zero,stepCost_jump _ _ _ hne,cost]
      ring] at hw
    simpa [before,after] using hw

theorem Along.step (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (j : ℤ)
    (h : |X (j+1)-X j| ≤ 1) :
    Along Λ z X (.site j (X j)) (.site (j+1) (X (j+1))) (stepCost Λ z j (X j) (X (j+1))) := by
  by_cases he : X (j+1) = X j
  · rw [he,stepCost_stay]
    have hc : charge Λ (.site j (X j)) (.site (j+1) (X j)) (pay Λ (z j) (X j) .stay) =
        cost Λ (j,X j) .stay z := by
      simp [charge,cost,duration_site]
    rw [← hc]
    exact Along.arc (.stay _ _) rfl he
  have hu : Through X (.mid j (min (X j) (X (j+1)))) := by
    rw [abs_le] at h
    simp only [Through]
    omega
  have hw := (hu.enter Λ z).append (hu.exit Λ z)
  simpa only [before,after,add_sub_cancel_left,Int.toNat_one,sub_add_cancel,travel,
    Finset.sum_range_one,Nat.cast_zero,add_zero] using hw

theorem Along.full (Λ : ℕ) (z : Environment) (X : ℤ → ℤ)
    (h : ∀ i, |X (i+1)-X i| ≤ 1) (j : ℤ) (n : ℕ) :
    Along Λ z X (.site j (X j)) (.site (j+n) (X (j+n))) (travel Λ z X j n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,add_zero,travel_zero]
    exact Along.nil _ _ rfl
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,travel_succ]
    exact ih.append (Along.step _ _ _ _ (h _))

theorem travel_between (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) {a b c : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    travel Λ z X a (c-a).toNat = travel Λ z X a (b-a).toNat + travel Λ z X b (c-b).toNat := by
  rw [show (c-a).toNat = (b-a).toNat+(c-b).toNat by omega,travel_add,
    show a+↑(b-a).toNat = b by omega]

theorem Through.along (hu : Through X u) (hv : Through X v) (Λ : ℕ) (z : Environment)
    (h : ∀ i, |X (i+1)-X i| ≤ 1) (hj : 2*j ≤ u.height) (he : u.height ≤ v.height) :
    Along Λ z X u v (toVertex Λ z X j v - toVertex Λ z X j u) := by
  rcases he.eq_or_lt with he|he
  · rw [hu.unique hv he,sub_self]
    exact Along.nil _ _ hv
  have h₁ : j ≤ after u := by cases u <;> simp only [after,Vertex.height] at * <;> omega
  have h₂ : after u ≤ before v := by
    cases u <;> cases v <;> simp only [after,before,Vertex.height] at * <;> omega
  have h₃ : before v ≤ after v := by cases v <;> simp [before,after]
  have hw := Along.full Λ z X h (after u) (before v - after u).toNat
  rw [show after u+↑(before v-after u).toNat = before v by omega] at hw
  have hh := ((hu.exit Λ z).append hw).append (hv.enter Λ z)
  rw [toVertex,toVertex,travel_between _ _ _ h₁ (h₂.trans h₃),travel_between _ _ _ h₂ h₃]
  convert hh using 1
  ring

theorem toVertex_start (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (j x : ℤ) :
    toVertex Λ z X j (.site j x) = 0 := by simp [toVertex,after,overhead]

theorem toVertex_end (Λ : ℕ) (z : Environment) (X : ℤ → ℤ) (j : ℤ) (n : ℕ) (x : ℤ) :
    toVertex Λ z X j (.site (j+n) x) = travel Λ z X j n := by
  simp [toVertex,after,overhead]

end
end KPZ.Road
