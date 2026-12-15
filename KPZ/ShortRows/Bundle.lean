module

public import KPZ.ShortRows.Test
public import KPZ.ShortRows.System
public import KPZ.Response.IndependentRows

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates

inductive Row
  | negOuter | negInner | posInner | posOuter
  deriving DecidableEq

namespace Row

instance : Fintype Row where
  elems := {negOuter, negInner, posInner, posOuter}
  complete i := by cases i <;> simp

@[simp] theorem card : Fintype.card Row = 4 := by decide

def inner : Row → Bool
  | .negInner | .posInner => true
  | .negOuter | .posOuter => false

def label (i : Row) (b c : Bool) := if i.inner then c else b

@[simp] theorem label_self (i : Row) (b : Bool) : i.label b b = b := by simp [label]

end Row

structure Bundle (R U W : Set Tile) (S : Set ℝ) (C ε : ℝ) where
  layout : Row → Layout
  cat : ∀ i, (layout i).Catalogue
  sys : ∀ i, (cat i).System S C ε
  rows : ∀ i, (layout i).rows ⊆ R
  scope : ∀ i, (layout i).scope ⊆ U
  small : U ⊆ R
  disjoint : Pairwise fun i j => Disjoint (layout i).rows (layout j).rows
  side : ∀ i, (layout i).scope ⊆ if i.inner then W else Wᶜ

namespace Bundle

variable {R U W : Set Tile} {S : Set ℝ} {C ε : ℝ} (B : Bundle R U W S C ε)

abbrev Entry := Σ i, (B.cat i).Entry

def op (a : B.Entry) : Operation C where
  region := (B.cat a.1).region a.2
  event := ((B.sys a.1).op a.2).event
  add := ((B.sys a.1).op a.2).add
  density := ((B.sys a.1).op a.2).density.trans (Sampler.increase ((B.sys a.1).le a.2))

theorem contained (a : B.Entry) : (B.op a).region ⊆ U :=
  (Layout.Catalogue.region_scope a.2).trans (B.scope a.1)

theorem share (i : Row) (p : Pair) (b c : Bool) :
    Set.EqOn (assignment W b c p) (pick (i.label b c) p) (B.layout i).scope := by
  unfold assignment Row.label
  have h := B.side i
  cases hi : i.inner
  · simp only [hi,Bool.false_eq_true,↓reduceIte] at h ⊢
    exact (fill_eqOn_compl _ _ _).mono h
  · simp only [hi,↓reduceIte] at h ⊢
    exact (fill_eqOn _ _ _).mono h

theorem card {n : ℕ} (hn : ∀ i, Fintype.card (B.cat i).Entry ≤ n) :
    Fintype.card B.Entry ≤ 4*n := by
  rw [Fintype.card_sigma]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hn i

def schedule (I : ∀ i, Finset (B.cat i).Entry) : Finset B.Entry :=
  Finset.univ.filter fun a => a.2 ∈ I a.1

@[simp] theorem scheduled (I : ∀ i, Finset (B.cat i).Entry) (i : Row) (j : (B.cat i).Entry) :
    (⟨i,j⟩ : B.Entry) ∈ B.schedule I ↔ j ∈ I i := by simp [schedule]

theorem apart {i : Row} {x : (B.cat i).Entry} {k : Row} {z : (B.cat k).Entry} {q : Tile}
    (hx : q ∈ (B.cat i).region x) (hz : q ∈ (B.cat k).region z) : i = k :=
  Classical.byContradiction fun h => Set.disjoint_left.mp (B.disjoint h)
    (Layout.Catalogue.in_rows hx) (Layout.Catalogue.in_rows hz)

abbrev Draws := Sampler B.op Finset.univ

variable {B} (a : B.Draws)

def outputs (i : Row) (y : Input) (t : a.X) (j : (B.cat i).Entry) :=
  ((B.sys i).op j).add.act (y,a.draw ⟨i,j⟩ t)

theorem writes (I : ∀ i, Finset (B.cat i).Entry) (hI : ∀ i, (B.cat i).Compatible (I i))
    (y : Input) (t : a.X) (i : Row) :
    (B.cat i).Writes (outputs a i y t) (I i) y (a.apply (B.schedule I) (y,t)) := by
  constructor
  · intro j hj
    apply a.selected (B.schedule I) y t ⟨i,j⟩ (Finset.mem_univ _) ((B.scheduled I i j).mpr hj)
    rintro ⟨k,z⟩ _ hz hn
    apply Set.disjoint_left.mpr
    intro q hq hr
    have he := B.apart (x := j) (z := z) hq hr
    subst k
    exact hn (congrArg (fun z => (⟨i,z⟩ : B.Entry))
      (hI i hj ((B.scheduled I i z).mp hz) hq hr))
  · intro q hq hs
    symm
    apply a.support
    rintro ⟨k,z⟩ _ hz hr
    by_cases he : i = k
    · subst k; exact hs z ((B.scheduled I i z).mp hz) hr
    · exact Set.disjoint_left.mp (B.disjoint he) hq (Layout.Catalogue.in_rows (a := z) hr)

abbrev Plans (B : Bundle R U W S C ε) := Bool → ∀ i, Finset (B.cat i).Entry

def pair (B : Bundle R U W S C ε) (I : B.Plans) : Sampler.Plans B.Entry :=
  (B.schedule (I false),B.schedule (I true))

theorem paired (I : B.Plans) (hI : ∀ b i, (B.cat i).Compatible (I b i))
    (y : Pair) (t : a.X × a.X) (b : Bool) (i : Row) :
    (B.cat i).Writes (outputs a i (pick b y) (pick b t)) (I b i) (pick b y)
      (pick b (a.joint (B.pair I) (y,t))) := by
  rw [Sampler.pick_joint]
  cases b
  · exact writes a _ (hI false) _ _ _
  · exact writes a _ (hI true) _ _ _

theorem assigned (I : B.Plans) (hI : ∀ b i, (B.cat i).Compatible (I b i))
    (y : Pair) (t : a.X × a.X) (b c : Bool) (i : Row) :
    (B.cat i).Writes (outputs a i (pick (i.label b c) y) (pick (i.label b c) t))
      (I (i.label b c) i) (assignment W b c y)
      (assignment W b c (a.joint (B.pair I) (y,t))) := by
  have ht := paired a I hI y t (i.label b c) i
  constructor
  · intro j hj
    exact ((B.share i _ b c).mono (Layout.Catalogue.region_scope j)).trans (ht.hit hj)
  · intro q hq hs
    by_cases hm : q ∈ (B.layout i).scope
    · exact (B.share i _ b c hm).trans ((ht.skip hq hs).trans (B.share i _ b c hm).symm)
    have he (d : Bool) := (paired a I hI y t d i).skip hq
      (fun j _ h => hm (Layout.Catalogue.region_scope j h))
    unfold assignment
    by_cases hw : q ∈ W
    · rw [fill_inside hw,fill_inside hw,he]
    · rw [fill_outside hw,fill_outside hw,he]

end Bundle

end
end KPZ.ShortRows
