module

public import KPZ.Fields.Planar

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {d x y z j : ℤ} {k l m n : ℕ} {p q r : History} {i : Bool} {b : ℝ}

def source (d : ℤ) (i : Bool) : ℤ := if i then d else 0

def shift (i : Bool) (x : ℤ) : ℤ := if i then x else x-1

def price (b : ℝ) (i : Bool) : ℝ := if i then b else 0

def maximum (d : ℤ) (b : ℝ) (r : History) := max (best r 0 : ℝ) (best r d + b)

def lagged (d : ℤ) (b : ℝ) (r : History) := max (best r (-1) : ℝ) (best r d + b)

structure Leads (d : ℤ) (b : ℝ) (r : History) (i : Bool) (x : ℤ) (k : ℕ) : Prop where
  path : Leg r (source d i) x k
  better : ∀ n : ℕ, Leg r (source d (!i)) x n → n + price b (!i) < k + price b i

theorem leg_bound (h : Leg r x y k) : k ≤ best r x := by
  obtain ⟨_,hp,_,hk⟩ := h
  exact hk.trans hp.le_best

theorem leg_reduce (h : Leg r x y k) (hl : l ≤ k) : Leg r x y l := by
  obtain ⟨_,hp,he,hk⟩ := h
  exact ⟨_,hp,he,hl.trans hk⟩

theorem leg_best (r : History) (x : ℤ) : ∃ y, Leg r x y (best r x) := by
  obtain ⟨w,hp,e⟩ := best_attained r x
  exact ⟨_,w,hp,rfl,by omega⟩

theorem leg_step (h : Leg [j] x y k) :
    (x = y ∧ k = 0) ∨ x = j ∧ ((y = x ∧ k ≤ 1) ∨ (y = x-1 ∨ y = x+1) ∧ k = 0) := by
  by_cases he : x = j
  · subst j
    have h' := (Reversal.step_iff x y k).mp h
    exact Or.inr ⟨rfl,by omega⟩
  obtain ⟨w,p,e,h⟩ := h
  cases p with
  | skip _ p => cases p; simp only [endpoint,score] at e h; omega
  | act a p => exact (he rfl).elim

theorem le_maximum (d : ℤ) (b : ℝ) (r : History) (i : Bool) :
    best r (source d i) + price b i ≤ maximum d b r := by
  cases i <;> simp [maximum,price,source]

theorem le_lagged (h : Leg r (shift i (source d i)) y k) (b : ℝ) :
    k + price b i ≤ lagged d b r := by
  apply (add_le_add_left (Nat.cast_le.mpr (leg_bound h)) (price b i)).trans
  cases i <;> simp [lagged,price,source,shift]

theorem Leads.before (h : Leads d b (p ++ q) i y m)
    (hp : Leg p (source d i) x k) (hq : Leg q x y l) (hm : m ≤ k+l) : Leads d b p i x k := by
  refine ⟨hp,fun n hn => ?_⟩
  have e := h.better (n+l) (hn.append hq)
  have hml : (m:ℝ) ≤ (k:ℝ)+l := by exact_mod_cast hm
  push_cast at e
  linarith

theorem Leads.ordered (h : Leads d b r false x k) (g : Leads d b r true y l) (hd : 0 < d) :
    x < y := by
  by_contra! he
  obtain ⟨m,n,hm,hn,he⟩ := Fields.exchange hd.le he h.path g.path
  have h₁ := h.better n hn
  have h₂ := g.better m hm
  have he' : (k:ℝ)+l ≤ (m:ℝ)+n := by exact_mod_cast he
  simp only [Bool.not_false,Bool.not_true] at h₁ h₂
  linarith

theorem Leads.frontier (h : Leads d b r i x k) (hd : 0 < d) (hm : Leg r (source d (!i)) y m)
    (hy : if i then x ≤ y else y ≤ x) :
    ∃ n : ℕ, Leg r (source d i) y n ∧ m + price b (!i) < n + price b i := by
  cases i
  · obtain ⟨n,l,hn,hl,he⟩ := Fields.exchange hd.le (show y ≤ x from hy) h.path hm
    refine ⟨n,hn,?_⟩
    have h₁ := h.better l hl
    have he' : (k:ℝ)+m ≤ (n:ℝ)+l := by exact_mod_cast he
    linarith
  · obtain ⟨l,n,hl,hn,he⟩ := Fields.exchange hd.le (show x ≤ y from hy) hm h.path
    refine ⟨n,hn,?_⟩
    have h₁ := h.better l hl
    have he' : (m:ℝ)+k ≤ (l:ℝ)+n := by exact_mod_cast he
    linarith

end
end KPZ.Delay
