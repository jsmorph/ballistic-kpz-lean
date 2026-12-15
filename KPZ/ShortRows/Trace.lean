module

public import KPZ.ShortRows.Chain

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates Response.Coordinates.Band

structure Point where
  time : ℝ
  site : ℤ

structure Walk (S : Set ℝ) (y : Input) (a b : Point) (w : List Move) : Prop where
  left : a.time ∈ S
  right : b.time ∈ S
  order : a.time ≤ b.time
  path : Segment (read y a.time b.time) a.site w
  stop : endpoint a.site w = b.site

def Both (S : Set ℝ) (y z : Input) (a b : Point) (w : List Move) :=
  Walk S y a b w ∧ Walk S z a b w

variable {S : Set ℝ} {y z : Input} {a b c : Point} {p w f q : List Move}

theorem Walk.concat (hp : Walk S y a b p) (hq : Walk S y b c q) (hy : Coarse.Sound S y) :
    Walk S y a c (p++q) :=
  ⟨hp.left,hq.right,hp.order.trans hq.order,hy.concat hp.left hp.right hq.right hp.order
    hq.order hp.path (by rw [hp.stop]; exact hq.path),by rw [endpoint_append,hp.stop,hq.stop]⟩

theorem Walk.empty (hy : Coarse.Sound S y) (ha : a.time ∈ S) : Walk S y a a [] :=
  ⟨ha,ha,le_rfl,hy.empty _ ha,rfl⟩

theorem Both.concat (hp : Both S y z a b p) (hq : Both S y z b c q)
    (hy : Coarse.Sound S y) (hz : Coarse.Sound S z) : Both S y z a c (p++q) :=
  ⟨hp.1.concat hq.1 hy,hp.2.concat hq.2 hz⟩

theorem Both.empty (hy : Coarse.Sound S y) (hz : Coarse.Sound S z) (ha : a.time ∈ S) :
    Both S y z a a [] := ⟨Walk.empty hy ha,Walk.empty hz ha⟩

variable {X : Type} {pt : X → Point} {arc toll : X → X → ℝ → Prop}

inductive Trace (S : Set ℝ) (y z : Input) (pt : X → Point)
    (arc toll : X → X → ℝ → Prop) : Point → Point → List Move → Prop
  | old {a b : Point} {p : List Move} : Both S y z a b p → Trace S y z pt arc toll a b p
  | marked {a b : Point} {p f q : List Move} {i j : X} : Both S y z a (pt i) p → Walk S z (pt i) (pt j) f →
      Both S y z (pt j) b q → Chain arc toll i j (earned (pt i).time (pt j).time f) →
      Trace S y z pt arc toll a b (p++f++q)

def Bridge (S : Set ℝ) (y z : Input) (pt : X → Point) (arc toll : X → X → ℝ → Prop) :=
  ∀ ⦃i j w⦄, Both S y z (pt i) (pt j) w →
    toll i j (earned (pt i).time (pt j).time w) ∨
      ∀ ⦃x t l m⦄, arc x i l → arc j t m →
        arc x t (l+earned (pt i).time (pt j).time w+m)

theorem Trace.concat (left : Trace S y z pt arc toll a b p)
    (right : Trace S y z pt arc toll b c q) (hy : Coarse.Sound S y) (hz : Coarse.Sound S z)
    (hb : Bridge S y z pt arc toll) : Trace S y z pt arc toll a c (p++q) := by
  cases left with
  | old h =>
    cases right with
    | old h' => exact .old (h.concat h' hy hz)
    | marked hp hf hq hc =>
      simpa only [List.append_assoc] using Trace.marked (h.concat hp hy hz) hf hq hc
  | @marked p f q i j hp hf hq hc =>
    cases right with
    | old h => simpa only [List.append_assoc] using Trace.marked hp hf (hq.concat h hy hz) hc
    | @marked p' f' q' k l hp' hf' hq' hc' =>
      have gap := hq.concat hp' hy hz
      have he := (hf.concat gap.2 hz).concat hf' hz
      have hh := hc.append hc' (hb gap)
      rw [← earned_append,← earned_append] at hh
      simpa only [List.append_assoc] using Trace.marked hp he hq' hh


theorem Walk.split (h : Walk S z a b w) (hz : Coarse.Sound S z) {u : ℝ}
    (hu : u ∈ S) (ha : a.time ≤ u) (hb : u ≤ b.time) :
    ∃ c : Point, ∃ p q, c.time = u ∧ w = p++q ∧ Walk S z a c p ∧ Walk S z c b q := by
  obtain ⟨p,q,rfl,hp,hq⟩ := hz.split h.left h.right hu ha hb h.path
  refine ⟨⟨u,endpoint a.site p⟩,p,q,rfl,rfl,⟨h.left,hu,ha,hp,rfl⟩,hu,h.right,hb,hq,?_⟩
  exact (endpoint_append ..).symm.trans h.stop

theorem Walk.cut (h : Walk S z a b (p++q)) (hz : Coarse.Sound S z) :
    ∃ c, Walk S z a c p ∧ Walk S z c b q := by
  obtain ⟨u,hu,ha,hb,hp,hq⟩ := hz.cut h.left h.right h.order h.path
  refine ⟨⟨u,endpoint a.site p⟩,⟨h.left,hu,ha,hp,rfl⟩,hu,h.right,hb,hq,?_⟩
  exact (endpoint_append ..).symm.trans h.stop

theorem Trace.single {i j : X} (h : Walk S z (pt i) (pt j) w)
    (hs : arc i j (earned (pt i).time (pt j).time w)) (hy : Coarse.Sound S y)
    (hz : Coarse.Sound S z) : Trace S y z pt arc toll (pt i) (pt j) w := by
  simpa using (Trace.marked (toll := toll) (Both.empty hy hz h.left) h
    (Both.empty hy hz h.right) (.single hs))

theorem Trace.of_short {u v : ℝ} (hy : Coarse.Sound S y) (hz : Coarse.Sound S z)
    (hb : Bridge S y z pt arc toll)
    (hs : ∀ ⦃c d p⦄, Walk S z c d p → u ≤ c.time → d.time ≤ v → p.length ≤ 1 →
      Trace S y z pt arc toll c d p)
    (h : Walk S z a b w) (ha : u ≤ a.time) (hd : b.time ≤ v) :
    Trace S y z pt arc toll a b w := by
  induction w generalizing a with
  | nil => exact hs h ha hd (by simp)
  | cons x w ih =>
    obtain ⟨c,h₁,h₂⟩ := Walk.cut (p := [x]) (q := w) h hz
    exact (hs h₁ ha (h₂.order.trans hd) (by simp)).concat
      (ih h₂ (ha.trans h₁.order)) hy hz hb

end
end KPZ.ShortRows
