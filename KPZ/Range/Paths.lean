module

public import KPZ.Range.Control
public import KPZ.Range.Cuts
public import KPZ.Response.Segment

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals
open Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {s : ℝ≥0} {C p r D A U H G R q v d t : ℝ} {i j o : ℤ} {S : Set ℝ}
  {ω : Slice} {ρ : Timeline} {B : Box} {m k : ℕ} {w : List Move}

theorem Regular.price {a b : ℝ} (h : Regular s ρ)
    (ha : a ∈ cuts s) (hb : b ∈ cuts s) (hab : a ≤ b) (hp : Path (ρ (a,b) B) i w) :
    reaches false (ρ (a,b)) i (endpoint i w) ∧
    passage a b i (endpoint i w) ρ ≤ speed*(b-a)-score w := by
  have hl : Leg (ρ (a,b) B) i (endpoint i w) (score w) := ⟨w,hp,rfl,le_rfl⟩
  obtain ⟨k,hk,hs⟩ := score_above ((Reversal.score_threshold (h.depth a ha b hb i)).mpr ⟨B,hl⟩)
  refine ⟨fun he => WithBot.coe_ne_bot (hk.symm.trans he),?_⟩
  rw [passage,Q0,score0_eq hk,span hab]
  exact sub_le_sub_left (Nat.cast_le.mpr hs) _

theorem Regular.bounded (h : Regular s ρ) (ht : Tracks s C p r (cuts s) ρ) :
    Bounded s C p r (ρ (0,s)) := by
  intro x hx B w hw
  obtain ⟨h₁,h₂⟩ := h.price (start_mem s) (finish_mem s) s.coe_nonneg hw
  rw [sub_zero] at h₂
  obtain ⟨h₃,ht'⟩ := ht x (endpoint x w) hx h₁ _ h₂
  refine ⟨h₃,?_⟩
  rintro u v rfl
  obtain ⟨l,m,he,hu,hv⟩ := hw.split_moves
  obtain ⟨a,ha,ha₀,ha₁,hl,hm⟩ := h.split he
  rw [← hl] at hu
  rw [← hm] at hv
  rcases ha₀.eq_or_lt with hs|hs
  · rw [← hs,h.start,empty] at hu
    cases hu
    exact ht'.start
  rcases ha₁.eq_or_lt with hf|hf
  · rw [hf,h.finish,empty] at hv
    cases hv
    simpa only [List.append_nil,Near,charge] using ht'.finish
  obtain ⟨hu',hu₀⟩ := h.price (start_mem s) ha ha₀ hu
  obtain ⟨hv',hv₀⟩ := h.price ha (finish_mem s) ha₁ hv
  rw [← endpoint_append] at hv' hv₀
  refine ht'.interior a ha hs hf (endpoint x u) hu' hv' ?_
  rw [score_append,Nat.cast_add]
  linarith only [hu₀,hv₀]

theorem measurable_Bounded (s : ℝ≥0) (C p r : ℝ) : MeasurableSet {ω | Bounded s C p r ω} := by
  unfold Bounded
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun x => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun _ => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun B => ?_
  let E := {l : History | ∀ w : List Move, Path l x w →
    0 ≤ 1 + (speed*s-score w)/beta s + C*r^p ∧
    ∀ u v, w = u++v →
      |(endpoint x u:ℝ)| ≤ C*(1 + (speed*s-score w)/beta s+C*r^p)*spatialWidth s}
  exact (show MeasurableSet E from MeasurableSet.of_discrete).preimage (measurable_pi_apply B)

theorem inside_of_prefix (h : ∀ u v, w = u++v → endpoint i u ∈ B) :
    Response.inside B i w := by
  induction w generalizing i with
  | nil => exact h [] [] rfl
  | cons a w ih =>
    exact ⟨h [] _ rfl,ih fun u v e => h (a::u) v (by rw [e]; rfl)⟩

theorem Bounded.safe (h : Bounded s C p r ω) (hc : Consistent ω) (hd : ∀ x, FiniteDepth ω x) :
    Safe s C p r ω := by
  intro x y hx hy
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp hy
  obtain ⟨w,hw,he,hs⟩ := Response.Segment.attained hc (hd x) hk.symm
  obtain ⟨A,hA⟩ := hw.exists
  obtain ⟨hl,hu⟩ := h x hx A w hA
  rw [Q0,score0_eq hk.symm,← hs]
  refine ⟨hl,fun B hB => ⟨score w,⟨w,hw.at_box hc ?_,he,le_rfl⟩,rfl⟩⟩
  exact inside_of_prefix fun u v e => hB _ (hu u v e)

theorem measurable_Safe (s : ℝ≥0) (C p r : ℝ) : MeasurableSet {ω | Safe s C p r ω} := by
  unfold Safe
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun x => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun y => ?_
  refine (MeasurableSet.const _).imp ((measurable_unreachable x y).compl.imp ?_)
  rw [Set.ofPred_and,Set.ofPred_forall]
  refine (measurableSet_le measurable_const (by fun_prop)).inter
    (MeasurableSet.iInter fun B => MeasurableSet.imp ?_ ?_)
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => (measurableSet_le measurable_const
      (by fun_prop)).imp (MeasurableSet.const _)
  · rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun k => ?_
    rw [Set.ofPred_and]
    exact ((show MeasurableSet {l : History | Leg l x y k} from MeasurableSet.of_discrete).preimage
      (measurable_pi_apply B)).inter (measurableSet_eq_fun (measurable_Q0 s x y) measurable_const)

end
end KPZ.Range
