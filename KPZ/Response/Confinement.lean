module

public import KPZ.Response.Segment
public import KPZ.Response.Options
import KPZ.Penalty.Basic

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Intervals

/-- The windows split the slices on either side of the marked cut. -/
abbrev CutFrame := Slices × Slices

namespace CutFrame

def slices (F : CutFrame) : Slices := (join F.1,join F.2)

def Valid (F : CutFrame) : Prop := Legal F.1 ∧ Legal F.2 ∧ Marked F.slices

theorem measurable_slices : Measurable slices :=
  (measurable_join.comp measurable_fst).prodMk (measurable_join.comp measurable_snd)

end CutFrame

namespace Prizes

def optionPath (J : Prizes) (F : CutFrame) (a : ℤ) (u : List Move)
    (w : ℤ) (v : List Move) (k : ℕ) :=
  J.arrive a F.1.1 + ↑((score u : ℝ) + k + score v + flatLevel (endpoint w v) F.2.2)

/-- All high-scoring option paths use the two windows of radius r and
stay in the common region of radius R between the windows. -/
def Confined (J : Prizes) (F : CutFrame) (z : ℤ) (r R : ℕ) (L : ℝ) : Prop :=
  ∀ a u w v k, Segment F.1.2 a u → Segment F.2.1 w v → Allowed z (endpoint a u) w k →
    ↑(J.free (join F.slices) - 5*L) ≤ J.optionPath F a u w v k →
    a ∈ window z r ∧ endpoint w v ∈ window z r ∧
      inside (window z R) a u ∧ inside (window z R) w v

variable {J : Prizes} {F : CutFrame} {x z w : ℤ} {r R k : ℕ} {L : ℝ}

theorem option_attained (hF : F.Valid) (hx : J.arrive x F.slices.1 ≠ ⊥) (w : ℤ) (k : ℕ) :
    ∃ a u v, Segment F.1.2 a u ∧ Segment F.2.1 w v ∧ endpoint a u = x ∧
      J.optionScore x w k F.slices = J.optionPath F a u w v k := by
  obtain ⟨a,b,l,ha,hl,he⟩ := via_exists hF.1 hx
  obtain ⟨u,hu,hx',hu'⟩ := Segment.attained hF.1.second (hF.1.right _) hl
  obtain ⟨c,m,hm,hc⟩ := hF.2.1.seed_attained w
  obtain ⟨v,hv,hc',hv'⟩ := Segment.attained hF.2.1.first (hF.2.1.left _) hm
  refine ⟨a,u,v,hu,hv,hx',?_⟩
  simp only [optionScore,optionPath,CutFrame.slices,he,hu',hv',hc',flatLevel,hc,Nat.cast_add]
  rw [ha,← WithBot.coe_add,← WithBot.coe_add]
  exact congrArg (fun a : ℝ => (a : WithBot ℝ)) (by ring)

theorem optionPath_measurable (J : Prizes) (a : ℤ) (u : List Move)
    (w : ℤ) (v : List Move) (k : ℕ) :
    Measurable (fun F => J.optionPath F a u w v k) :=
  ((J.measurable_arrive a).comp measurable_fst.fst).add
    (measurable_bot_coe.comp (measurable_const.add
      ((measurable_flatLevel _).comp measurable_snd.snd)))

open scoped Penalty in
theorem confined_measurable (J : Prizes) (z : ℤ) (r R : ℕ) (L : ℝ) :
    MeasurableSet {F | J.Confined F z r R L} := by
  have hm : Measurable (fun F : CutFrame => (↑(J.free (join F.slices)-5*L) : WithBot ℝ)) :=
    measurable_bot_coe.comp
      ((J.measurable_free.comp (measurable_join.comp CutFrame.measurable_slices)).sub measurable_const)
  simp only [Confined,imp_iff_or_not,Set.ofPred_forall]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun u => MeasurableSet.iInter fun w =>
    MeasurableSet.iInter fun v => MeasurableSet.iInter fun k => ?_
  simp only [Set.ofPred_or]
  exact ((((MeasurableSet.const _).union
    (measurableSet_le hm (J.optionPath_measurable a u w v k)).compl).union
    (MeasurableSet.const _)).union
    ((Segment.measurable w v).preimage measurable_snd.fst).compl).union
    ((Segment.measurable a u).preimage measurable_fst.snd).compl

end Prizes

end Response

end
end KPZ
