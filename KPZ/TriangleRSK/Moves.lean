module

public import KPZ.TriangleRSK.Local
public import KPZ.Triangle.Volume

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

namespace RSK

variable {n i j k r : ℕ} {x y : Table n} {u : ℝ}

abbrev row (k : ℕ) (p : Node n) := p.1.1+p.1.2 = k
abbrev selected (k i j : ℕ) := i+j < k ∧ (i+j)%2=k%2
abbrev earlier (k : ℕ) (p : Node n) := selected k p.1.1 p.1.2

def base (x : Table n) (p : Node n) := lower x p.1.1 p.1.2
def wall (x : Table n) (p : Node n) := lower x p.1.1 p.1.2 + upper x p.1.1 p.1.2

theorem outside (h : ∀ hp : i+j<n, x ⟨(i,j),hp⟩ = y ⟨(i,j),hp⟩) :
    read x i j = read y i j := by
  unfold read
  split
  · exact h ‹_›
  · rfl

theorem independent_base (x y : Table n) (h : ∀ p, ¬ row k p → x p = y p)
    (p : Node n) (hp : row k p) : base x p = base y p := by
  apply lower_congr
  intro i j hij
  apply outside
  intro hi
  exact h _ (by unfold row at *; dsimp; omega)

theorem independent_wall (x y : Table n) (h : ∀ p, ¬ earlier k p → x p = y p)
    (p : Node n) (hp : earlier k p) : wall x p = wall y p := by
  unfold wall
  apply congrArg₂ (· + ·)
  · apply lower_congr
    intro i j hij
    exact outside fun _ => h _ (by unfold earlier selected at *; dsimp; omega)
  · apply upper_congr
    intro i j hij
    exact outside fun _ => h _ (by unfold earlier selected at *; dsimp; omega)

theorem adjust_vol (k : ℕ) :
    MeasurePreserving (adjust (row k) (base (n := n))) volume volume :=
  adjust_preserving _ (by unfold base; fun_prop) independent_base

theorem flip_vol (k : ℕ) :
    MeasurePreserving (flip (earlier k) (wall (n := n))) volume volume :=
  flip_preserving _ (by unfold wall; fun_prop) independent_wall

def shift (k : ℕ) : Table n ≃ᵐ Table n where
  toFun := adjust (row k) base
  invFun := adjust (row k) (fun x i => -base x i)
  left_inv x := by
    funext p
    by_cases hp : row k p
    · have hh := independent_base (adjust (row k) base x) x
        (fun i hi => ite_eq_right hi) p hp
      unfold adjust at hh ⊢
      rw [ite_eq_left hp,ite_eq_left hp]
      dsimp only
      rw [hh]
      ring
    · simp [adjust,hp]
  right_inv x := by
    funext p
    by_cases hp : row k p
    · have hh := independent_base (adjust (row k) (fun x i => -base x i) x) x
        (fun i hi => ite_eq_right hi) p hp
      unfold adjust at hh ⊢
      rw [ite_eq_left hp,ite_eq_left hp]
      dsimp only
      rw [hh]
      ring
    · simp [adjust,hp]
  measurable_toFun := (adjust_vol k).measurable
  measurable_invFun := by
    apply Measurable.of_eval
    intro p
    change Measurable (fun x : Table n => adjust (row k) (fun x i => -base x i) x p)
    by_cases hp : row k p <;> simp only [adjust,base,hp,↓reduceIte] <;> fun_prop

def reflectRow (k : ℕ) : Table n → Table n := flip (earlier k) wall

theorem reflectRow_twice (k : ℕ) : Function.Involutive (reflectRow (n := n) k) := by
  intro x
  funext p
  by_cases hp : earlier k p
  · have hh := independent_wall (reflectRow k x) x (fun i hi => ite_eq_right hi) p hp
    unfold reflectRow flip at hh ⊢
    rw [ite_eq_left hp,hh,ite_eq_left hp,sub_sub_cancel]
  · simp [reflectRow,flip,hp]

def reflect (k : ℕ) : Table n ≃ᵐ Table n :=
  ⟨(reflectRow_twice k).toPerm _,(flip_vol k).measurable,(flip_vol k).measurable⟩

/-- Add the new antidiagonal and reflect every earlier antidiagonal
of the same parity. -/
def step (k : ℕ) : Table n ≃ᵐ Table n := (shift k).trans (reflect k)

def stages (n : ℕ) : ℕ → Table n ≃ᵐ Table n
  | 0 => MeasurableEquiv.refl _
  | k+1 => (stages n k).trans (step k)

theorem stages_volume (n k : ℕ) : MeasurePreserving (stages n k) volume volume := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih => exact (flip_vol k).comp ((adjust_vol k).comp ih)

end RSK

end
end KPZ.Triangle
