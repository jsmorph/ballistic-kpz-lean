module

public import KPZ.ShortRows.Return

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates Response.Coordinates.Band

def Below (R : Set Tile) (y z : Input) := ∀ i ∈ R, y i ≤ z i

variable {S : Set ℝ} {R : Set Tile} {y z : Input} {B : Box} {u v a b : ℝ}
    {p q : Point} {w : List Move}

theorem subrect {D : Box} (hl : u ≤ a) (hr : b ≤ v) (hd : D ⊆ B) :
    rectangle a b D ⊆ rectangle u v B :=
  fun _ hi => ⟨(Int.floor_mono hl).trans hi.1,hi.2.1.trans_le (Int.ceil_mono hr),hd hi.2.2⟩

theorem Below.read (h : Below (rectangle a b B) y z) (hy : Regular y) (hz : Regular z) :
    (Coordinates.read y a b B).Sublist (Coordinates.read z a b B) := by
  rw [Coordinates.read,Coordinates.read]
  split
  · apply flatten_sublist
    intro i
    let m := ⌊a⌋+(i.val:ℤ)
    have hi : ⌊a⌋ ≤ m ∧ m < ⌈b⌉ := by unfold m; omega
    obtain ⟨n,⟨he,he'⟩,hs⟩ := (((hy.stabilizes a b m B).and
      (hz.stabilizes a b m B)).and (hz.sparse m B)).exists
    change (unit y a b m B).Sublist (unit z a b m B)
    rw [← he,← he']
    apply flatten_sublist
    intro j
    rw [piece,piece]
    split
    · exact atom_mono (fun x => h (m,x.val) ⟨hi.1,hi.2,x.property⟩ n j) (hs j)
    exact List.Sublist.refl _
  exact List.Sublist.refl _

theorem Reach.restrict {g : ℝ} (hg : Reach S B y p q g) (hy : Regular y) (hz : Regular z)
    (h : Below (rectangle p.time q.time B) y z) : Reach S B z p q g := by
  obtain ⟨w,hw,hi,he⟩ := hg
  obtain ⟨f,hf,hl⟩ := Coarse.lift_single (hw.path.at_box (hy.consistent _ _) hi) (h.read hy hz)
  have h₁ := hl.confines B hi
  exact ⟨f,⟨hw.left,hw.right,hw.order,h₁.segment (hz.consistent _ _) hf,
    hl.endpoint_eq.trans hw.stop⟩,h₁,he.trans (hl.earned_le _ _)⟩

theorem Layout.Preserves.of_below {A : Layout} (hy : Regular y) (hz : Regular z)
    (h : Below (rectangle (A.cut 0) (A.cut A.K) A.box) y z) : A.Preserves S y z :=
  fun _ _ _ hu hv hg => hg.restrict hy hz
    (fun i hi => h i (subrect hu hv (Finset.Subset.refl _) hi))

theorem read_eq (h : Set.EqOn y z (rectangle a b B)) : read y a b B = read z a b B :=
  local_read fun m hm hm' x hx => h (show (m,x) ∈ rectangle a b B from ⟨hm,hm',hx⟩)

theorem Walk.copy_visits (hw : Walk S z p q w) (hy : Regular y) (hz : Regular z)
    (h : ∀ m : ℤ, ⌊p.time⌋ ≤ m → m < ⌈q.time⌉ → ∀ x, visits p.site w x →
      y (m,x) = z (m,x)) : Walk S y p q w := by
  classical
  obtain ⟨D,hD⟩ := (Coarse.confined p.site w).exists
  let B := D.filter (visits p.site w)
  have hi : inside B p.site w := inside.of_visits fun _ h =>
    Finset.mem_filter.mpr ⟨h.mem hD,h⟩
  refine ⟨hw.left,hw.right,hw.order,hi.segment (hy.consistent _ _) ?_,hw.stop⟩
  rw [local_read (w := z) (fun m hm hn x hx => h m hm hn _ (Finset.mem_filter.mp hx).2)]
  exact hw.path.at_box (hz.consistent _ _) hi

theorem dist_visit {x i j : ℤ} (h : w.length ≤ 1) (hi : visits x w i) (hj : visits x w j) :
    |(i:ℝ)-j| ≤ 1 := by
  have hh : (i-j).natAbs ≤ 1 := by
    cases w with
    | nil =>
      obtain ⟨p,q,hpq,rfl⟩ := hi
      obtain ⟨f,g,hfg,rfl⟩ := hj
      simp only [eq_comm (a := []),List.append_eq_nil_iff] at hpq hfg
      simp [hpq.1,hfg.1]
    | cons a w =>
      have he : w = [] := by simpa using h
      subst w
      have ends {k : ℤ} (hk : visits x [a] k) : k = x ∨ k = a.dest x := by
        rcases visits.cons_iff.mp hk with rfl|⟨p,q,hpq,rfl⟩
        · exact Or.inl rfl
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hpq.symm
        exact Or.inr rfl
      rcases ends hi with rfl|rfl <;> rcases ends hj with rfl|rfl <;>
        cases a <;> simp [Move.dest]
  simpa using (show ((i-j).natAbs:ℝ) ≤ 1 by exact_mod_cast hh)

end
end KPZ.ShortRows
