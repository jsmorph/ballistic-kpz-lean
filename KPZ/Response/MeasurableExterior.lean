module

public import KPZ.Response.LocalWeights

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Prizes

private theorem prefix_iff (J K : Prizes) (F G : CutFrame) (z t : ℤ) (r : ℕ) :
    (∃ a, J.Prefix K F G z t r a) ↔ J.Prefix K F G z t r 0 ∨
      ∃ x : ℤ, J.Prefix K F G z t r
        ((K.arrive (x+t) G.1.1).unbotD 0 - (J.arrive x F.1.1).unbotD 0) := by
  constructor
  · rintro ⟨a,ha⟩
    by_cases h : ∃ x ∈ window z r, J.arrive x F.1.1 ≠ ⊥
    · obtain ⟨x,hx,hr⟩ := h
      obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp hr
      right
      refine ⟨x,?_⟩
      rwa [ha _ hx,← hb,← WithBot.coe_add,WithBot.unbotD_coe,WithBot.unbotD_coe,
        add_sub_cancel_left]
    · push Not at h
      left
      intro x hx
      rw [ha _ hx,h _ hx]
      simp
  · rintro (h|⟨x,h⟩)
    · exact ⟨0,h⟩
    · exact ⟨_,h⟩

theorem prefix_measurable (J K : Prizes) (z t : ℤ) (r : ℕ) :
    MeasurableSet {p : CutFrame × CutFrame | ∃ a, J.Prefix K p.1 p.2 z t r a} := by
  have hm (a : CutFrame × CutFrame → ℝ) (ha : Measurable a) :
      MeasurableSet {p | J.Prefix K p.1 p.2 z t r (a p)} := by
    simp only [Prefix,Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((K.measurable_arrive _).comp measurable_snd.fst.fst)
        (((J.measurable_arrive _).comp measurable_fst.fst.fst).add (measurable_bot_coe.comp ha))
  simp only [prefix_iff,Set.ofPred_or,Set.ofPred_exists]
  refine (hm _ measurable_const).union (MeasurableSet.iUnion fun x => hm _ ?_)
  exact ((measurable_unbotD _).comp
    ((K.measurable_arrive _).comp measurable_snd.fst.fst)).sub
      ((measurable_unbotD _).comp ((J.measurable_arrive _).comp measurable_fst.fst.fst))

end Prizes

namespace CutFrame

private theorem suffix_iff (F G : CutFrame) (z t : ℤ) (r : ℕ) :
    (∃ b, F.Suffix G z t r b) ↔
      F.Suffix G z t r (flatLevel (z+t) G.2.2 - flatLevel z F.2.2) := by
  constructor
  · rintro ⟨b,hb⟩
    rwa [hb z (by simp),add_sub_cancel_left]
  · exact fun h => ⟨_,h⟩

theorem suffix_measurable (z t : ℤ) (r : ℕ) :
    MeasurableSet {p : CutFrame × CutFrame | ∃ b, p.1.Suffix p.2 z t r b} := by
  simp only [suffix_iff]
  simp only [Suffix,Set.ofPred_forall]
  refine MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_eq_fun ((measurable_flatLevel _).comp measurable_snd.snd.snd)
    (((measurable_flatLevel _).comp measurable_fst.snd.snd).add
      (((measurable_flatLevel _).comp measurable_snd.snd.snd).sub
        ((measurable_flatLevel _).comp measurable_fst.snd.snd)))

theorem interior_measurable (z t : ℤ) (R : ℕ) :
    MeasurableSet {p : CutFrame × CutFrame | p.1.Interior p.2 z t R} := by
  have hm : Measurable (fun r : History => r.map (Equiv.addRight t)) := .of_discrete
  exact (measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd.fst.snd)
    (hm.comp ((measurable_pi_apply _).comp measurable_fst.fst.snd))).inter
      (measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd.snd.fst)
        (hm.comp ((measurable_pi_apply _).comp measurable_fst.snd.fst)))

end CutFrame

theorem Experiment.exterior_measurable (e f : Experiment) (z t : ℤ) (r : ℕ) :
    MeasurableSet {p : CutFrame × CutFrame | e.Exterior f p.1 p.2 z t r} :=
  (e.A.prefix_measurable f.A z t r).inter
    ((e.B.prefix_measurable f.B z t r).inter (CutFrame.suffix_measurable z t r))

end Response

end
end KPZ
