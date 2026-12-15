module

public import KPZ.Triangle.Arm
public import KPZ.TriangleRSK.Basic
public import KPZ.Triangle.Reindex

@[expose] public section

namespace KPZ.Triangle

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open Set
variable {i j k m n : ℕ} {u v : ℝ}

abbrev Side (m : ℕ) := {p : ℕ × ℕ // p.1 < p.2 ∧ p.1 + p.2 < 2*m}

def upper (p : Side m) : Node (2*m) := ⟨p.1,p.2.2⟩

def lower (p : Side m) : Node (2*m) := ⟨(p.1.2,p.1.1),by have := p.2.2;dsimp;omega⟩

def center (i : Fin m) : Node (2*m) := ⟨(i,i),by dsimp;omega⟩

instance (m : ℕ) : Fintype (Side m) :=
  Fintype.ofInjective upper (fun _ _ h => Subtype.ext (congrArg (fun u : Node (2*m) => u.val) h))

abbrev Strip (m : ℕ) := Side m → ℝ

def combine (m : ℕ) : Fin m ⊕ Side m ⊕ Side m ≃ Node (2*m) where
  toFun := Sum.elim center (Sum.elim upper lower)
  invFun p :=
    if h : p.1.1 = p.1.2 then .inl ⟨p.1.1,by have := p.2;omega⟩
    else if h' : p.1.1 < p.1.2 then .inr (.inl ⟨p.1,h',p.2⟩)
    else .inr (.inr ⟨(p.1.2,p.1.1),by dsimp;omega,by dsimp;have := p.2;omega⟩)
  left_inv := by
    rintro (i|p|p)
    · simp [center]
    · have ht := p.2.1
      simp [upper,ht.ne,ht]
    · have ht := p.2.1
      simp [lower,ht.ne',ht.le]
  right_inv p := by
    apply Subtype.ext
    dsimp only
    split_ifs with h h'
    · exact Prod.ext rfl h
    · rfl
    · rfl

def first (i : Fin (m+1)) : Side (m+1) := ⟨(i,i.val+1),by dsimp;omega,by dsimp;omega⟩

def second (i : Fin m) : Side (m+1) := ⟨(i,i.val+2),by dsimp;omega,by dsimp;omega⟩

def past (p : Side m) : Side (m+1) :=
  ⟨(p.1.1,p.1.2+2),by have := p.2.1;dsimp;omega,by have := p.2.2;dsimp;omega⟩

def peel (m : ℕ) : Fin (m+1) ⊕ Fin m ⊕ Side m ≃ Side (m+1) where
  toFun := Sum.elim first (Sum.elim second past)
  invFun p :=
    if h : p.1.2 = p.1.1+1 then .inl ⟨p.1.1,by have := p.2.2;omega⟩
    else if h' : p.1.2 = p.1.1+2 then .inr (.inl ⟨p.1.1,by have := p.2.2;omega⟩)
    else .inr (.inr ⟨(p.1.1,p.1.2-2),by dsimp;have := p.2.1;omega,
      by dsimp;have := p.2.2;have := p.2.1;omega⟩)
  left_inv := by
    rintro (i|i|p)
    · simp [first]
    · simp [second]
    · have ht := p.2.1
      simp [past,show ¬p.1.2+2 = p.1.1+1 by omega,ht.ne']
  right_inv p := by
    apply Subtype.ext
    dsimp only
    split_ifs with h h'
    · exact Prod.ext rfl h.symm
    · exact Prod.ext rfl h'.symm
    · exact Prod.ext rfl (Nat.sub_add_cancel (by have := p.2.1;omega))

end
end KPZ.Triangle
