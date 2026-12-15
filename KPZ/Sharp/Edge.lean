module

public import KPZ.Sharp.Walls

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower

def offers (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) (ω : Inputs) :=
  insert A {x | ∃ a b q p, Link g c i k ω a b q p ∧ x = max (-B) q}

def edge (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) (ω : Inputs) :=
  sInf (offers g c i k A B ω)

variable {c : Setup} {g : Grid} {i j h k l : ℤ} {ω : Inputs} {a b v : Vertex}
  {q A B r : ℝ} {p : List Vertex}

theorem offers_nonempty (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) (ω : Inputs) :
    (offers g c i k A B ω).Nonempty := Set.insert_nonempty _ _

theorem offers_bounded (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) (ω : Inputs) :
    BddBelow (offers g c i k A B ω) := by
  refine ⟨min A (-B),?_⟩
  rintro x (rfl|⟨_,_,_,_,_,rfl⟩)
  · exact min_le_left _ _
  exact (min_le_right _ _).trans (le_max_left _ _)

theorem edge_le (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) (ω : Inputs) :
    edge g c i k A B ω ≤ A :=
  csInf_le (offers_bounded _ _ _ _ _ _ _) (Set.mem_insert _ _)

theorem edge_lower (ha : 0 ≤ A) (hb : 0 ≤ B) (g : Grid) (c : Setup) (i k : ℤ)
    (ω : Inputs) : -B ≤ edge g c i k A B ω := by
  apply le_csInf (offers_nonempty _ _ _ _ _ _ _)
  rintro x (rfl|⟨_,_,_,_,_,rfl⟩)
  · exact (neg_nonpos.mpr hb).trans ha
  exact le_max_left _ _

theorem Link.le (hl : Link g c i k ω a b q p) (A B : ℝ) :
    edge g c i k A B ω ≤ max (-B) q :=
  csInf_le (offers_bounded _ _ _ _ _ _ _) (.inr ⟨a,b,q,p,hl,rfl⟩)

theorem edge_lt :
    edge g c i k A B ω < r ↔ A < r ∨ ∃ a b q p, Link g c i k ω a b q p ∧ max (-B) q < r := by
  constructor
  · intro h
    obtain ⟨x,hx,hx'⟩ := exists_lt_of_csInf_lt (offers_nonempty _ _ _ _ _ _ _) h
    rcases hx with rfl|⟨a,b,q,p,hl,rfl⟩
    · exact .inl hx'
    exact .inr ⟨a,b,q,p,hl,hx'⟩
  rintro (ha|⟨a,b,q,p,hl,hq⟩)
  · exact (edge_le _ _ _ _ _ _ _).trans_lt ha
  exact (hl.le A B).trans_lt hq

theorem edge_realize (h : edge g c i k A B ω < r) (hr : r ≤ A) :
    ∃ a b q p, Link g c i k ω a b q p ∧ q < r := by
  obtain ⟨a,b,q,p,hl,hq⟩ := (edge_lt.mp h).resolve_left hr.not_gt
  exact ⟨a,b,q,p,hl,(le_max_right _ _).trans_lt hq⟩

theorem link_iff : Link g c i k ω a b q p ↔
    OnWall c i ω a ∧ OnWall c (i+1) ω b ∧ Permitted {v | band g c k v} a b p ∧
    c.cost (labelAt c i a ω) (labelAt c (i+1) b ω) (walkPay c.Λ ω.1 a p) = q := by
  constructor
  · rintro ⟨ha,hb,hp,hs⟩
    exact ⟨ha,hb,⟨hp.choose_spec.1.itinerary,hs⟩,hp.pay⟩
  rintro ⟨ha,hb,⟨hp,hs⟩,rfl⟩
  exact ⟨ha,hb,⟨_,hp.realize _ _,rfl⟩,hs⟩

theorem edge_below :
    edge g c i k A B ω < r ↔ A < r ∨ ∃ a b p,
      OnWall c i ω a ∧ OnWall c (i+1) ω b ∧ Permitted {v | band g c k v} a b p ∧
      -B < r ∧ c.cost (labelAt c i a ω) (labelAt c (i+1) b ω) (walkPay c.Λ ω.1 a p) < r := by
  rw [edge_lt]
  apply or_congr_right
  constructor
  · rintro ⟨a,b,q,p,hl,hq⟩
    obtain ⟨ha,hb,hp,rfl⟩ := link_iff.mp hl
    exact ⟨a,b,p,ha,hb,hp,max_lt_iff.mp hq⟩
  rintro ⟨a,b,p,ha,hb,hp,hq⟩
  exact ⟨a,b,_,p,link_iff.mpr ⟨ha,hb,hp,rfl⟩,max_lt_iff.mpr hq⟩

theorem edge_measurable (g : Grid) (c : Setup) (i k : ℤ) (A B : ℝ) :
    Measurable (edge g c i k A B) := by
  refine measurable_of_Iio fun r => measurableSet_setOfPred.mpr ?_
  change Measurable (fun ω => edge g c i k A B ω < r)
  simp_rw [edge_below]
  apply measurable_const.or
  refine Measurable.exists fun a => Measurable.exists fun b => Measurable.exists fun p => ?_
  exact (c.on_measurable true _ _).and ((c.on_measurable true _ _).and
    (measurable_const.and (measurable_const.and
      ((measurable_cost c (A := labelAt c i a) (B := labelAt c (i+1) b) p
        measurable_const measurable_const (c.value_regular _ _ _).meas
        (c.value_regular _ _ _).meas).lt measurable_const))))

end
end KPZ.Sharp
