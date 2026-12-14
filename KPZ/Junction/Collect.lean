module

public import KPZ.Junction.Savings

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

def Slow (J : ℕ) (z y : Point) := (J:ℤ) ≤ y.1-z.1 ∧ 2*|y.2-z.2| ≤ y.1-z.1

structure Separated (J T : ℕ) (z y : Point) (w : List Point) : Prop where
  direct : Slow J z y
  first : ∀ x ∈ w, Slow J z (past T x)
  last : ∀ x ∈ w, Slow J (future T x) y
  between : w.Pairwise (fun x x' => Slow J (future T x) (past T x'))

variable {J P T : ℕ} {z y x : Point} {w : List Point}

theorem Slow.cone (h : Slow J z y) : Cone z y := by
  unfold Cone
  have := abs_nonneg (y.2-z.2)
  have := h.2
  omega

theorem Slow.plan (h : Slow J z y) (hs : Spacing J P) : ∃ w, Plan J z y w :=
  plan_slow hs h.1 h.2

theorem window_ahead (h : 0 < T) (x : Point) : Ahead (past T x) (future T x) := by
  simp only [Ahead,Cone,past,future,sub_self,abs_zero]
  omega

theorem Separated.drop (h : Separated J T z y (x::w)) : Separated J T z y w :=
  ⟨h.direct,fun _ hu => h.first _ (List.mem_cons_of_mem _ hu),
    fun _ hu => h.last _ (List.mem_cons_of_mem _ hu), (List.pairwise_cons.mp h.between).2⟩

theorem Separated.after (h : Separated J T z y (x::w)) : Separated J T (future T x) y w :=
  ⟨h.last _ List.mem_cons_self,(List.pairwise_cons.mp h.between).1,h.drop.last,h.drop.between⟩

structure Ordered (z y : Point) (l : List Point) : Prop where
  start : ∀ x ∈ l, Cone z x
  finish : ∀ x ∈ l, Cone x y
  order : l.Pairwise Ahead

theorem Plan.ordered_between (h : Plan J z y w) : Ordered z y w :=
  ⟨fun _ hx => (h.between hx).1,fun _ hx => (h.between hx).2,h.ordered⟩

theorem Ordered.append {a b : Point} {l : List Point} (h : Plan J z a w) (k : Ordered b y l)
    (hab : Ahead a b) (hby : Cone b y) : Ordered z y (w++l) := by
  refine ⟨?_,?_,List.pairwise_append.mpr ⟨h.ordered,k.order,?_⟩⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact (h.between hx).1
    exact h.cone.trans (hab.1.trans (k.start x hx))
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact (h.between hx).2.trans (hab.1.trans hby)
    exact k.finish x hx
  exact fun _ hx _ hy => hab.shift (h.between hx).2 (k.start _ hy)

namespace Setup

variable (c : Setup)

def collected (P T : ℕ) (w : List Point) (ω : Inputs) :=
  (w.map (fun x => c.saving P T x ω)).sum

theorem collect (hs : Spacing J P) (ht : 0 < T) (h : Separated J T z y w) (ω : Inputs) :
    ∃ l, Ordered z y l ∧ ∃ q p, c.Follows ω (c.junction P z ω) (c.junction P y ω) q p ∧
      q + c.collected P T w ω ≤ c.chargeList P l ω := by
  induction w generalizing z with
  | nil =>
    obtain ⟨w,hw⟩ := h.direct.plan hs
    obtain ⟨q,p,hq,hq',_⟩ := c.connect_free hs hw ω
    exact ⟨w,hw.ordered_between,q,p,hq,by simpa [collected] using (le_abs_self q).trans hq'⟩
  | cons x w ih =>
    rcases (c.saving_nonneg P T x ω).eq_or_lt with he|he
    · obtain ⟨l,hl,q,p,hq,hq'⟩ := ih h.drop
      exact ⟨l,hl,q,p,hq,by simpa [collected,← he] using hq'⟩
    obtain ⟨l,hl,q,p,hq,hq'⟩ := ih h.after
    obtain ⟨m,hm⟩ := (h.first x List.mem_cons_self).plan hs
    obtain ⟨r,t,hr,hr',_⟩ := c.connect_free hs hm ω
    obtain ⟨v,hv,_⟩ := savingAt_positive he
    refine ⟨m++l,Ordered.append hm hl (window_ahead ht x) h.after.direct.cone,
      _,_,(hr.append hv).append hq,?_⟩
    rw [chargeList_append]
    have hs' : c.collected P T (x::w) ω = c.saving P T x ω + c.collected P T w ω := rfl
    rw [hs']
    change r + -(c.saving P T x ω) + q + _ ≤ _
    linarith [(le_abs_self r).trans hr']

def allowance (P : ℕ) (z y : Point) (ω : Inputs) :=
  2*joinBound P*Lattice.bestList z (y.1-z.1).toNat 1 (fun x => c.light P x ω) -
    (c.residual P y ω-c.residual P z ω)

theorem collected_le (hs : Spacing J P) (ht : 0 < T) :
    ∀ᵐ ω ∂inputs c.Λ, ∀ z y w, Separated J T z y w →
      c.collected P T w ω ≤ c.allowance P z y ω := by
  filter_upwards [c.balance_le] with ω hw z y w h
  obtain ⟨l,hl,q,p,hq,hq'⟩ := c.collect hs ht h ω
  have hb := hw _ _ _ _ hq
  have hv := valid_of_ahead hl.order hl.start hl.finish h.direct.cone.time
  have hh := hv.le_bestList (fun x => c.light_nonneg P x ω)
  rw [allowance,le_sub_iff_add_le,add_comm]
  exact ((add_le_add hb le_rfl).trans hq').trans
    (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) (joinBound_pos _).le))

end Setup

end
end KPZ.Junction
