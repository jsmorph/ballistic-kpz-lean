module

public import KPZ.ShortRows.Prefix

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates Response.Coordinates.Band

/-- A terminal piece on the original clocks, starting at the final contact. -/
def Returns (S : Set ℝ) (y z : Input) (P : Point → Prop) (a b : Point) (w : List Move) :=
  Walk S y a b w ∨ ∃ c p q, P c ∧ w = p++q ∧ Walk S z a c p ∧ Walk S y c b q

variable {S : Set ℝ} {y z : Input} {a b c : Point} {p w f q : List Move}
    {P : Point → Prop}

theorem Returns.concat (hy : Coarse.Sound S y) (hz : Coarse.Sound S z)
    (hp : Walk S z a b p) (hl : Returns S y z P a b p) (hr : Returns S y z P b c q) :
    Returns S y z P a c (p++q) := by
  rcases hr with hh|⟨t,u,v,ht,rfl,hu,hv⟩
  · rcases hl with h|⟨t,u,v,ht,rfl,hu,hv⟩
    · exact .inl (h.concat hh hy)
    exact .inr ⟨t,u,v++q,ht,List.append_assoc ..,hu,hv.concat hh hy⟩
  exact .inr ⟨t,p++u,v,ht,(List.append_assoc ..).symm,hp.concat hu hz,hv⟩

theorem Returns.of_short {u v : ℝ} (hy : Coarse.Sound S y) (hz : Coarse.Sound S z)
    (hs : ∀ ⦃c d p⦄, Walk S z c d p → u ≤ c.time → d.time ≤ v → p.length ≤ 1 →
      Walk S y c d p ∨ P d)
    (h : Walk S z a b w) (ha : u ≤ a.time) (hd : b.time ≤ v) :
    Returns S y z P a b w := by
  have short {c d p} (hp : Walk S z c d p) (hc : u ≤ c.time) (hl : d.time ≤ v)
      (hn : p.length ≤ 1) : Returns S y z P c d p :=
    (hs hp hc hl hn).imp_right fun h' => ⟨d,p,[],h',(List.append_nil _).symm,hp,
      Walk.empty hy hp.right⟩
  induction w generalizing a with
  | nil => exact short h ha hd (by simp)
  | cons x w ih =>
    obtain ⟨c,h₁,h₂⟩ := Walk.cut (p := [x]) (q := w) h hz
    exact Returns.concat hy hz h₁ (short h₁ ha (h₂.order.trans hd) (by simp))
      (ih h₂ (ha.trans h₁.order))

namespace Layout

variable {ι : Type} (A : Layout) (d : Data ι A.r A.D A.δ)

def Near (S : Set ℝ) (i : ι) (j : ℕ) (x : Point) :=
  x.time ∈ S ∧ A.front j ≤ x.time ∧ x.time ≤ A.back j ∧ |(x.site:ℝ)-A.pos d i j| ≤ A.R

structure Isolated (S : Set ℝ) (y z : Input) (i : ι) (j : ℕ) : Prop where
  cuts : A.Cuts S
  old : Coarse.Sound S y
  new : Coarse.Sound S z
  valid : j < A.K
  control : A.Control S y
  returns : ∀ ⦃c⦄, A.Near d S i j c →
    Reach S A.box z c (A.endPt d i (j+1)) (-A.L)
  before : read y (A.cut j) (A.front j) = read z (A.cut j) (A.front j)
  after : read y (A.back j) (A.cut (j+1)) = read z (A.back j) (A.cut (j+1))
  decision : ∀ ⦃a b w⦄, Walk S z a b w → A.front j ≤ a.time → b.time ≤ A.back j →
    w.length ≤ 1 → Walk S y a b w ∨ |(b.site:ℝ)-A.pos d i j| ≤ A.R

variable {A d} {i : ι} {j : ℕ} {g : ℝ}

theorem Isolated.terminal (h : A.Isolated d S y z i j)
    (hw : Walk S z a b w) (ha : a.time = A.cut j) (hb : b.time = A.cut (j+1)) :
    Returns S y z (A.Near d S i j) a b w := by
  obtain ⟨c,p,q,hc,rfl,hp,hq⟩ := hw.split h.new (h.cuts.front j h.valid)
    (ha.le.trans (A.begins j).le) ((A.middle j).trans ((A.ends j).le.trans hb.ge))
  obtain ⟨l,v,r,hl,rfl,hv,hr⟩ := hq.split h.new (h.cuts.back j h.valid)
    (hc.le.trans (A.middle j)) ((A.ends j).le.trans hb.ge)
  have hp' := hp.copy (y := y) (by rw [ha,hc]; exact h.before)
  have hr' := hr.copy (y := y) (by rw [hl,hb]; exact h.after)
  refine Returns.concat h.old h.new hp (.inl hp')
    (Returns.concat h.old h.new hv ?_ (.inl hr'))
  refine Returns.of_short h.old h.new ?_ hv hc.ge hl.le
  intro x t w hs hu hv hw
  exact (h.decision hs hu hv hw).imp_right fun hd => ⟨hs.right,hu.trans hs.order,hv,hd⟩

theorem Isolated.recover (h : A.Isolated d S y z i j)
    (ha : a.time = A.cut j) (hb : b.time = A.cut (j+1)) (hg : Reach S A.box z a b g) :
    g ≤ A.L ∨ Reach S A.box z a (A.endPt d i (j+1)) (g-2*A.L) := by
  obtain ⟨w,hw,hi,he⟩ := hg
  have short {c : Point} {q} (hq : Walk S y c b q) (hc : A.cut j ≤ c.time)
      (hj : c.site ∈ A.box) : earned c.time b.time q ≤ A.L := by
    have hh := h.control (Nat.le_succ j) h.valid hq hc hb.le (.inl hj)
    push_cast at hh
    linarith only [hh,mul_nonneg A.price.le (abs_nonneg ((b.site:ℝ)-c.site))]
  rcases h.terminal hw ha hb with ho | ⟨t,p,q,ht,rfl,hp,hq⟩
  · exact .inl (he.trans (short ho ha.ge hi.start))
  have hx : t.site ∈ A.box := by rw [← hp.stop]; exact hi.append.2.start
  have hl := short hq (ha.ge.trans hp.order) hx
  have hr : Reach S A.box z a t (earned a.time t.time p) := ⟨p,hp,hi.append.1,le_rfl⟩
  rw [earned_append _ t.time] at he
  exact .inr ((hr.concat (h.returns ht) h.new).mono (by linarith))

end Layout

end
end KPZ.ShortRows
