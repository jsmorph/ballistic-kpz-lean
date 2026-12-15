module

public import KPZ.Response.Offer
public import KPZ.Response.RingUpdate

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks Intervals

namespace Experiment

def offer (e : Experiment κ) (b : ℝ) (x : ℤ) (ω : Slice) : Offer :=
  ⟨e.A.arrive x ω, e.B.arrive x ω + ↑b⟩

def candidate (e : Experiment κ) (b : ℝ) (x : ℤ) (p : Slices) : WithBot ℝ :=
  (e.offer b x p.1).payoff x (fun i => flatLevel i p.2)

def G (e : Experiment κ) (b : ℝ) (p : Slices) : ℝ :=
  (⨆ x, e.candidate b x p).unbotD 0

variable {e : Experiment κ} {x y : ℤ} {b : ℝ} {ω : Slice} {p : Slices}

theorem active_iff : (e.offer b x ω).Active ↔
    e.A.arrive x ω ≠ ⊥ ∨ e.B.arrive x ω ≠ ⊥ := by
  simp [Offer.Active,Offer.value,offer]
  tauto

theorem active_finite (e : Experiment κ) (b : ℝ) (hd : ∀ i, FiniteDepth ω i) :
    {x | (e.offer b x ω).Active}.Finite := by
  simp_rw [active_iff,Set.ofPred_or]
  exact (e.A.arrive_finite hd).union (e.B.arrive_finite hd)

theorem active_nonempty (e : Experiment κ) (b : ℝ) (hd : ∀ i, FiniteDepth ω i) :
    ∃ x, (e.offer b x ω).Active := by
  obtain ⟨i,hi⟩ := e.B.nonempty
  obtain ⟨k,hk,_⟩ := score_above ((Reversal.score_threshold (hd (e.B.site i)) (y := e.B.site i)
    (k := 0)).mpr ⟨∅,Leg.wait _ _⟩)
  exact ⟨_,active_iff.mpr (Or.inr
    (lt_of_lt_of_le (WithBot.bot_lt_coe _) (Prizes.le_arrive hi hk)).ne')⟩

theorem candidate_measurable (e : Experiment κ) (x : ℤ) :
    Measurable (fun r : ℝ × Slices => e.candidate r.1 x r.2) := by
  let a := fun r : ℝ × Slices => (e.offer r.1 x r.2.1).left
  let b := fun r : ℝ × Slices => (e.offer r.1 x r.2.1).right
  have ha : Measurable a := (e.A.measurable_arrive _).comp measurable_snd.fst
  have hb : Measurable b := ((e.B.measurable_arrive _).comp measurable_snd.fst).add
    (measurable_bot_coe.comp measurable_fst)
  have he (r : ℝ × Slices) : e.candidate r.1 x r.2 =
      max (a r) (b r) + ↑(if b r ≤ a r then flatLevel (x-1) r.2.2 else flatLevel x r.2.2) := by
    by_cases h : (e.offer r.1 x r.2.1).Lower
    · rw [candidate,Offer.payoff_lower h, max_eq_left (show b r ≤ a r from h),
        ite_eq_left (show b r ≤ a r from h)]
    · have h' : ¬b r ≤ a r := h
      rw [candidate,Offer.payoff_upper h,max_eq_right (le_of_not_ge h'),ite_eq_right h']
  simp_rw [he]
  exact (ha.sup hb).add (measurable_bot_coe.comp (Measurable.ite (measurableSet_le hb ha)
    ((measurable_flatLevel _).comp measurable_snd.snd)
    ((measurable_flatLevel _).comp measurable_snd.snd)))

theorem G_joint (e : Experiment κ) : Measurable (fun r : ℝ × Slices => e.G r.1 r.2) :=
  (measurable_unbotD 0).comp (Measurable.iSup e.candidate_measurable)

theorem G_measurable (e : Experiment κ) (b : ℝ) : Measurable (e.G b) := by
  have h := e.G_joint.comp (show Measurable (fun p : Slices => (b,p)) from
    measurable_const.prodMk measurable_id)
  simpa only [Function.comp_def] using h

theorem G_greatest (e : Experiment κ) (b : ℝ) (hd : ∀ i, FiniteDepth p.1 i) :
    IsGreatest (Set.range fun x => e.candidate b x p) (↑(e.G b p)) := by
  let f := fun x => e.candidate b x p
  have hf : (Set.range f).Finite := by
    apply (((e.active_finite b hd).image f).insert ⊥).subset
    rintro _ ⟨x,rfl⟩
    by_cases h : (e.offer b x p.1).Active
    · exact Set.mem_insert_of_mem ⊥ ⟨x,h,rfl⟩
    · exact Set.mem_insert_iff.mpr (Or.inl (Offer.inactive_payoff h _ _))
  have hm : IsGreatest (Set.range f) (⨆ x, f x) :=
    ⟨(Set.range_nonempty f).csSup_mem hf,fun _ hx => le_csSup hf.bddAbove hx⟩
  have hn : (⨆ x, f x) ≠ ⊥ := by
    obtain ⟨x,hx⟩ := e.active_nonempty b hd
    have he : f x ≠ ⊥ := WithBot.add_ne_bot.mpr ⟨hx,WithBot.coe_ne_bot⟩
    exact (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr he) (hm.2 (Set.mem_range_self x))).ne'
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hn
  have he : e.G b p = a := by
    change WithBot.unbotD 0 (⨆ x, f x) = a
    rw [← ha,WithBot.unbotD_coe]
  rw [he,ha]
  exact hm

theorem le_G (e : Experiment κ) (b : ℝ) (hd : ∀ i, FiniteDepth p.1 i) (x : ℤ) :
    e.candidate b x p ≤ ↑(e.G b p) :=
  (e.G_greatest b hd).2 (Set.mem_range_self x)

theorem G_attained (e : Experiment κ) (b : ℝ) (hd : ∀ i, FiniteDepth p.1 i) :
    ∃ x, (e.offer b x p.1).Active ∧ e.candidate b x p = ↑(e.G b p) := by
  obtain ⟨x,hx⟩ := (e.G_greatest b hd).1
  refine ⟨x,?_,hx⟩
  by_contra hn
  exact WithBot.coe_ne_bot (hx.symm.trans (Offer.inactive_payoff hn _ _))

theorem lower_mono (he : e.Separated) (hc : Consistent ω) (hd : ∀ i, FiniteDepth ω i)
    (hxy : x ≤ y) (hy : (e.offer b y ω).Active) (hl : (e.offer b y ω).Lower) :
    (e.offer b x ω).Lower := by
  have hne : (e.offer b y ω).left ≠ ⊥ := by rwa [← Offer.lower_value hl]
  have hp : (e.offer b y ω).left + (e.offer b x ω).right ≤
      (e.offer b x ω).left + (e.offer b y ω).right := by
    simp only [offer,← add_assoc]
    exact add_le_add_left (he.ordered.planar hc hd hxy) _
  apply (WithBot.add_le_add_iff_left hne).mp
  apply hp.trans
  rw [add_comm (e.offer b y ω).left]
  exact add_le_add_right hl _

theorem target_strict (he : e.Separated) (hc : Consistent ω) (hd : ∀ i, FiniteDepth ω i)
    (hxy : x < y) (hy : (e.offer b y ω).Active) :
    (e.offer b x ω).target x < (e.offer b y ω).target y := by
  have hl := lower_mono he hc hd hxy.le hy
  by_cases hg : (e.offer b y ω).Lower
  · simp [Offer.target,hg,hl hg,hxy]
  · have hm := ((e.offer b x ω).target_le x).2
    rw [show (e.offer b y ω).target y = y by simp [Offer.target,hg]]
    exact hm.trans_lt hxy

end Experiment

end Response

end
end KPZ
