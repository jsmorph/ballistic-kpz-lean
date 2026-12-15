module

public import KPZ.ShortRows.Locate

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates Response.Coordinates.Band

variable {S : Set ℝ} {y z : Input} {a b : Point} {w : List Move}

theorem Walk.copy (h : Walk S z a b w) (he : read y a.time b.time = read z a.time b.time) :
    Walk S y a b w :=
  ⟨h.left,h.right,h.order,by rw [he]; exact h.path,h.stop⟩

namespace Layout
variable {ι : Type} (A : Layout)

structure Cuts (S : Set ℝ) : Prop where
  panel : ∀ j ≤ A.K, A.cut j ∈ S
  front : ∀ j < A.K, A.front j ∈ S
  back : ∀ j < A.K, A.back j ∈ S

variable (d : Data ι A.r A.D A.δ)

/-- The common clocks with only the additions for line i are f i.  Every
changed decision on a copy z is available on the corresponding f i. -/
structure Copy (S : Set ℝ) (y z : Input) (f : ι → Input) : Prop where
  cuts : A.Cuts S
  old : Coarse.Sound S y
  new : Coarse.Sound S z
  one : ∀ i, Coarse.Sound S (f i)
  control : A.Control S y
  into : ∀ i, A.Preserves S y (f i)
  out : ∀ i, A.Preserves S (f i) z
  outer : ∀ j < A.K,
    read y (A.cut j) (A.front j) = read z (A.cut j) (A.front j) ∧
    read y (A.back j) (A.cut (j+1)) = read z (A.back j) (A.cut (j+1))
  decision : ∀ j < A.K, ∀ ⦃a b w⦄, Walk S z a b w →
    A.front j ≤ a.time → b.time ≤ A.back j → w.length ≤ 1 →
    Walk S y a b w ∨ ∃ i, Walk S (f i) a b w ∧ inside A.box a.site w ∧
      |(a.site:ℝ)-A.pos d i j| ≤ A.R ∧ |(b.site:ℝ)-A.pos d i j| ≤ A.R

variable {A d} {f : ι → Input} {j : ℕ} {U : ι → ℕ → ℝ}

namespace Copy

variable (h : A.Copy d S y z f)

include h

theorem glue : Bridge S y z (Node.pt (A := A) (d := d)) (arc S f) toll :=
  h.control.bridge h.old h.one h.into

theorem panel (hj : j < A.K) (hw : Walk S z a b w) (ha : a.time = A.cut j)
    (hb : b.time = A.cut (j+1)) :
    Trace S y z (Node.pt (A := A) (d := d)) (arc S f) toll a b w := by
  obtain ⟨c,p,q,hc,rfl,hp,hq⟩ := hw.split h.new (h.cuts.front j hj)
    (ha.le.trans (A.begins j).le) ((A.middle j).trans ((A.ends j).le.trans hb.ge))
  obtain ⟨l,v,r,hl,rfl,hv,hr⟩ := hq.split h.new (h.cuts.back j hj)
    (hc.le.trans (A.middle j)) ((A.ends j).le.trans hb.ge)
  have hp' := hp.copy (y := y) (by rw [ha,hc]; exact (h.outer j hj).1)
  have hr' := hr.copy (y := y) (by rw [hl,hb]; exact (h.outer j hj).2)
  refine (Trace.old ⟨hp',hp⟩).concat (Trace.concat ?_ (.old ⟨hr',hr⟩) h.old h.new h.glue)
    h.old h.new h.glue
  refine Trace.of_short h.old h.new h.glue ?_ hv hc.ge hl.le
  intro x t l h₁ h₂ h₃ h₄
  rcases h.decision j hj h₁ h₂ h₃ h₄ with h₀|⟨i,hw',hi,he,hg⟩
  · exact .old ⟨h₀,h₁⟩
  let a : A.Node d := ⟨x,j,i,hj,h₂,h₁.order.trans h₃,he⟩
  let b : A.Node d := ⟨t,j,i,hj,h₂.trans h₁.order,h₃,hg⟩
  exact Trace.single (i := a) (j := b) h₁ ⟨rfl,l,hw',hi,le_rfl⟩ h.old h.new

theorem trace (hj : j ≤ A.K) (hw : Walk S z a b w) (ha : a.time = A.cut 0)
    (hb : b.time = A.cut j) :
    Trace S y z (Node.pt (A := A) (d := d)) (arc S f) toll a b w := by
  induction j generalizing b w with
  | zero =>
    have he : a.time = b.time := ha.trans hb.symm
    exact .old ⟨hw.copy (by rw [he]; funext B; rw [h.old.mesh.empty hw.right,
      h.new.mesh.empty hw.right]),hw⟩
  | succ j ih =>
    have hj' : j ≤ A.K := Nat.le_of_succ_le hj
    obtain ⟨c,p,q,hc,rfl,hp,hq⟩ := hw.split h.new (h.cuts.panel j hj')
      (ha.le.trans (A.cut_mono (Nat.zero_le j))) ((A.cut_mono j.le_succ).trans hb.ge)
    exact (ih hj' hp hc).concat (h.panel hj hq hc hb) h.old h.new h.glue

theorem outcome (hl : A.Links d S f) (hu : ∀ i, A.Follows d S (f i) i (U i)) :
    Outcome d S A.u (A.cut A.K) A.saving A.H A.e y z := by
  constructor
  · intro i
    have hh := (hu i).score A.K le_rfl
    have ho := h.out i (a := A.endPt d i 0) (b := A.endPt d i A.K) le_rfl le_rfl hh.reach
    obtain ⟨p,hp,_,he⟩ := ho
    have hw := hp.path
    have hs := hp.stop
    simp only [endPt,cut_zero,first_site,last_site] at he hw hs
    refine ⟨p,hw,hs,le_trans ?_ he⟩
    have hc := (abs_le.mp ((hu i).close A.K le_rfl)).1
    change _ ≤ _ - _*A.n at hc
    rw [rate_total] at hc
    linarith! only [hc,A.F_pos,A.error]
  · intro x w hw
    have hp : Walk S z ⟨A.u,x⟩ ⟨A.cut A.K,endpoint x w⟩ w :=
      ⟨by rw [← A.cut_zero]; exact h.cuts.panel _ (Nat.zero_le _),
        h.cuts.panel _ le_rfl,A.cut_zero.ge.trans (A.cut_mono (Nat.zero_le _)),hw,rfl⟩
    cases h.trace le_rfl hp A.cut_zero.symm rfl with
    | old ht => exact .inl ht.1.path
    | @marked p v q i j h₁ h₂ h₃ ht =>
      exact .inr ⟨_,h₂.left,_,h₂.right,h₁.1.order,h₂.order,h₃.1.order,_,_,p,v,q,rfl,
        h₁.1.path,h₁.1.stop,h₂.path,h₂.stop,h₃.1.path,A.mem_box.mp i.mem,
        A.mem_box.mp j.mem,locate ht h.one hl hu⟩

end Copy
end Layout

end
end KPZ.ShortRows
