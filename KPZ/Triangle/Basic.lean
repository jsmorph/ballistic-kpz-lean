module

public import KPZ.Reference.Flat
public import KPZ.ReferenceSpatial.Disjoint

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k n m r : ℕ} {u v a b : ℝ} {z : Environment}

/-- Site `(i,j)` denotes `(i+1,j+1)` in the one-based triangle. -/
abbrev Node (n : ℕ) := {p : ℕ × ℕ // p.1 + p.2 < n}

instance (n : ℕ) : Fintype (Node n) := by
  let f (p : Node n) : Fin n × Fin n :=
    (⟨p.1.1,by have := p.property;omega⟩,⟨p.1.2,by have := p.property;omega⟩)
  apply Fintype.ofInjective f
  intro p q hp
  exact Subtype.ext (Prod.ext (congrArg (fun w => w.1.val) hp) (congrArg (fun w => w.2.val) hp))

abbrev Table (n : ℕ) := Node n → ℝ

def read (x : Table n) (i j : ℕ) := if h : i+j < n then x ⟨(i,j),h⟩ else 0

theorem read_eq (x : Table n) (p : Node n) : read x p.1.1 p.1.2 = x p := by
  rw [read,dite_eq_left p.property]

@[fun_prop] theorem continuous_read (n i j : ℕ) :
    Continuous (fun x : Table n => read x i j) := by
  by_cases h : i+j < n <;> simp only [read,h,↓reduceDIte] <;> fun_prop

def score (x : Table n) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | r+1, i, j => read x i j + max (score x r (i+1) j) (score x r i (j+1))

def value (x : Table n) := score x n 0 0

@[fun_prop] theorem continuous_score (n r i j : ℕ) :
    Continuous (fun x : Table n => score x r i j) := by
  induction r generalizing i j with
  | zero => exact continuous_const
  | succ r ih => exact (continuous_read n i j).add ((ih _ _).max (ih _ _))

@[fun_prop] theorem continuous_value (n : ℕ) : Continuous (value (n := n)) :=
  continuous_score n n 0 0

def site (m : ℕ) (p : Node (2*m)) : ℤ × ℤ :=
  (2*(m:ℤ)-1-p.1.1-p.1.2,(m:ℤ)-p.1.1)

theorem site_injective (m : ℕ) : Function.Injective (site m) := by
  intro p q h
  simp only [site,Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext (by omega) (by omega))

def weights (m : ℕ) : Environment → Table (2*m) := ReferenceSpatial.select (site m)

theorem weights_law (m : ℕ) :
    MeasurePreserving (weights m) field (Measure.pi fun _ => expMeasure 1) := by
  refine ⟨(ReferenceSpatial.select_law (site_injective m)).measurable,?_⟩
  exact (ReferenceSpatial.select_law (site_injective m)).map_eq.trans
    (Measure.infinitePi_eq_pi _)

theorem read_weights (h : i+j+r+1 = 2*m) (z : Environment) :
    read (weights m z) i j = z r ((m:ℤ)-i) := by
  rw [read,dite_eq_left (by omega : i+j < 2*m)]
  change z (2*(m:ℤ)-1-i-j) ((m:ℤ)-i) = _
  rw [show 2*(m:ℤ)-1-i-j = r by omega]

theorem score_weights (h : i+j+r = 2*m) (z : Environment) :
    score (weights m z) r i j = ascend r 0 z ((m:ℤ)-i) + 2*r := by
  induction r generalizing i j with
  | zero => simp [score,ascend]
  | succ r ih =>
    rw [score,read_weights (r := r) (by omega),ih (by omega),ih (by omega)]
    simp only [ascend,Reference.up,forward,Nat.cast_add,Nat.cast_one,
      show (m:ℤ)-(i+1) = (m:ℤ)-i-1 by ring,max_add_add_right]
    ring

theorem value_weights (m : ℕ) (z : Environment) :
    value (weights m z) = flat m z + 4*m := by
  rw [value,score_weights (by omega),flat]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,sub_zero]
  ring

end
end KPZ.Triangle
