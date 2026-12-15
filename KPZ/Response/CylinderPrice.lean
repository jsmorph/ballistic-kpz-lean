module

public import KPZ.Response.RampMass

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Ramp

/-- Scores on the two faces, measured from a deterministic alternative
of value zero.  An endpoint pair can have several exterior realizations. -/
structure Prices where
  pay : ℤ → ℤ → ℝ → Prop
  bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y p, pay x y p → p ≤ K

namespace Prices

variable {P : Prices} {x : ℤ} {p M : ℝ} {r s : History} {w : List Move}

def totals (P : Prices) (r : History) : Set ℝ :=
  insert 0 {v | ∃ x w p, P.pay x (endpoint x w) p ∧ Path r x w ∧ v = p + score w}

def maximum (P : Prices) (r : History) := sSup (P.totals r)

theorem cost (hw : Path r x w) : (score w : ℝ) ≤ r.length :=
  Nat.cast_le.mpr ((Nat.le_add_left _ _).trans ((decision_bound x w).trans hw.length_le))

theorem points {K : ℝ} (hk : 0 ≤ K) (h : ∀ x y p, P.pay x y p → p ≤ K) (r : History) :
    ∀ v ∈ P.totals r, v ≤ K + r.length := by
  rintro v (rfl|⟨x,w,p,hp,hw,rfl⟩)
  · positivity
  exact add_le_add (h _ _ _ hp) (cost hw)

theorem bdd (P : Prices) (r : History) : BddAbove (P.totals r) := by
  obtain ⟨K,hk,h⟩ := P.bounded
  exact ⟨_,fun _ hv => points hk h r _ hv⟩

theorem nonneg (P : Prices) (r : History) : 0 ≤ P.maximum r :=
  le_csSup (P.bdd r) (Set.mem_insert _ _)

theorem offer (hp : P.pay x (endpoint x w) p) (hw : Path r x w) :
    p + score w ≤ P.maximum r :=
  le_csSup (P.bdd r) (Or.inr ⟨x,w,p,hp,hw,rfl⟩)

theorem upper (hm : 0 ≤ M)
    (h : ∀ x w p, P.pay x (endpoint x w) p → Path r x w → p + score w ≤ M) :
    P.maximum r ≤ M := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  rintro v (rfl|⟨x,w,p,hp,hw,rfl⟩)
  · exact hm
  exact h _ _ _ hp hw

theorem bound {K : ℝ} (hk : 0 ≤ K) (h : ∀ x y p, P.pay x y p → p ≤ K) (r : History) :
    P.maximum r ≤ K + r.length :=
  csSup_le ⟨0,Set.mem_insert _ _⟩ (points hk h r)

theorem mono (P : Prices) (h : r.Sublist s) : P.maximum r ≤ P.maximum s := by
  apply upper (P.nonneg _)
  intro x w p hp hw
  obtain ⟨q,hq,he,hl,_⟩ := hw.insert h
  rw [← he] at hp
  exact (add_le_add le_rfl (Nat.cast_le.mpr hl)).trans (offer hp hq)

/-- Fixing the histories on either side of a subinterval yields prices
on that subinterval. -/
def sub (P : Prices) (a b : History) : Prices where
  pay x y c := ∃ i f g p, P.pay i (endpoint y g) p ∧ Path a i f ∧ endpoint i f = x ∧
    Path b y g ∧ c = p + score f + score g
  bounded := by
    obtain ⟨K,hk,h⟩ := P.bounded
    refine ⟨K + a.length + b.length,by positivity,?_⟩
    rintro _ _ _ ⟨_,_,_,_,hp,hf,_,hg,rfl⟩
    exact add_le_add (add_le_add (h _ _ _ hp) (cost hf)) (cost hg)

theorem maximum_sub (P : Prices) (a b : History) (r : History) :
    (P.sub a b).maximum r = P.maximum (a++r++b) := by
  apply le_antisymm
  · apply upper (P.nonneg _)
    rintro _ w _ ⟨i,f,g,p,hp,hf,rfl,hg,rfl⟩ hw
    rw [← endpoint_append] at hg
    have he := offer (P := P) (x := i) (w := f++w++g) (p := p)
      (by rwa [endpoint_append,endpoint_append]) ((hf.append hw).append hg)
    simp only [score_append,Nat.cast_add] at he
    linarith only [he]
  apply upper ((P.sub a b).nonneg _)
  intro i v p hp hv
  obtain ⟨w,g,rfl,hw,hg⟩ := hv.split
  obtain ⟨f,w,rfl,hf,hw⟩ := hw.split
  rw [endpoint_append,endpoint_append] at hp
  rw [endpoint_append] at hg
  have he := offer (P := P.sub a b) (p := p + score f + score g)
    ⟨i,f,g,p,hp,hf,rfl,hg,rfl⟩ hw
  simp only [score_append,Nat.cast_add]
  linarith only [he]

end Prices

end Ramp

end Response

end
end KPZ
