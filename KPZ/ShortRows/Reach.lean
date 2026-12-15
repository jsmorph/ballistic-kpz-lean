module

public import KPZ.ShortRows.Trace

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates Response.Coordinates.Band

def Reach (S : Set ℝ) (B : Box) (y : Input) (a b : Point) (g : ℝ) :=
  ∃ p, Walk S y a b p ∧ inside B a.site p ∧ g ≤ earned a.time b.time p

structure Best (S : Set ℝ) (B : Box) (y : Input) (a b : Point) (g : ℝ) : Prop where
  reach : Reach S B y a b g
  bound : ∀ ⦃h⦄, Reach S B y a b h → h ≤ g

variable {S : Set ℝ} {B : Box} {y z : Input} {a b c : Point} {g h : ℝ}

theorem Reach.mono (hg : Reach S B y a b g) (hh : h ≤ g) : Reach S B y a b h := by
  obtain ⟨p,hp,hi,ht⟩ := hg
  exact ⟨p,hp,hi,hh.trans ht⟩

theorem Reach.empty (hy : Coarse.Sound S y) (ha : a.time ∈ S) (hi : a.site ∈ B) :
    Reach S B y a a 0 :=
  ⟨[],Walk.empty hy ha,hi,by simp [earned,score]⟩

theorem Reach.concat (hg : Reach S B y a b g) (hh : Reach S B y b c h)
    (hy : Coarse.Sound S y) : Reach S B y a c (g+h) := by
  obtain ⟨p,hp,hi,ht⟩ := hg
  obtain ⟨q,hq,hj,hu⟩ := hh
  exact ⟨p++q,hp.concat hq hy,Coarse.inside_join hi (by rwa [hp.stop]),
    by rw [earned_append _ b.time]; exact add_le_add ht hu⟩

theorem Reach.lift (hg : Reach S B y a b g) (hz : Regular z) (ha : Coarse.Adds y z) :
    Reach S B z a b g := by
  obtain ⟨p,hp,hi,ht⟩ := hg
  obtain ⟨q,hq,hl⟩ := ha.one hz hp.path
  exact ⟨q,⟨hp.left,hp.right,hp.order,hq,hl.endpoint_eq.trans hp.stop⟩,hl.confines _ hi,
    ht.trans (hl.earned_le _ _)⟩

theorem Reach.copy (hg : Reach S B y a b g) (hy : Regular y) (hz : Regular z)
    (he : read y a.time b.time B = read z a.time b.time B) : Reach S B z a b g := by
  obtain ⟨p,hp,hi,ht⟩ := hg
  have hh := hp.path.at_box (hy.consistent _ _) hi
  rw [he] at hh
  exact ⟨p,⟨hp.left,hp.right,hp.order,hi.segment (hz.consistent _ _) hh,hp.stop⟩,hi,ht⟩

theorem Reach.split (hg : Reach S B y a b g) (hy : Coarse.Sound S y) {u : ℝ}
    (hu : u ∈ S) (ha : a.time ≤ u) (hb : u ≤ b.time) :
    ∃ c : Point, ∃ l m, c.time = u ∧ Reach S B y a c l ∧ Reach S B y c b m ∧ g ≤ l+m := by
  obtain ⟨p,hp,hi,ht⟩ := hg
  obtain ⟨c,f,q,hc,rfl,hf,hq⟩ := hp.split hy hu ha hb
  rw [earned_append _ c.time] at ht
  exact ⟨c,_,_,hc,⟨f,hf,hi.append.1,le_rfl⟩,
    ⟨q,hq,by rw [← hf.stop]; exact hi.append.2,le_rfl⟩,ht⟩

theorem Reach.best (hg : Reach S B y a b g) (hy : Regular y) :
    ∃ h, Best S B y a b h := by
  classical
  let P := fun k : ℕ => ∃ p, Walk S y a b p ∧ inside B a.site p ∧ score p = k
  let n := (read y a.time b.time B).length
  have len {p} (hp : Walk S y a b p) (hi : inside B a.site p) : score p ≤ n :=
    (Nat.le_add_left _ _).trans ((decision_bound a.site p).trans
      (hp.path.at_box (hy.consistent _ _) hi).length_le)
  obtain ⟨p,hp,hi,_⟩ := hg
  obtain ⟨f,hf,hj,hs⟩ := Nat.findGreatest_spec (P := P) (len hp hi) ⟨p,hp,hi,rfl⟩
  refine ⟨earned _ _ f,⟨f,hf,hj,le_rfl⟩,?_⟩
  rintro l ⟨q,hq,hk,hl⟩
  apply hl.trans
  refine sub_le_sub ?_ le_rfl
  rw [hs]
  exact Nat.cast_le.mpr (Nat.le_findGreatest (P := P) (len hq hk) ⟨q,hq,hk,rfl⟩)

theorem Reach.eq_time (hg : Reach S B y a b g) (hy : Coarse.Sound S y)
    (he : a.time = b.time) : g ≤ 0 := by
  obtain ⟨p,hp,_,ht⟩ := hg
  obtain ⟨C,hC⟩ := hp.path.exists
  rw [he,hy.mesh.empty hp.right] at hC
  cases hC
  simpa [earned,he,score] using ht

end
end KPZ.ShortRows
