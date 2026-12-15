module

public import KPZ.Response.PairInsert

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Coarse

open Band

open Exposure

variable {S : Set ℝ} {y z : Input} {a b c u v : ℝ} {i j : ℤ} {w t g f : List Move}

def Apart (ω : Slice) (i : ℤ) (w : List Move) (j : ℤ) (t : List Move) : Prop :=
  ∀ᶠ B : Box in atTop, ¬ Meets i w j t (ω B)

theorem Apart.measurable (i : ℤ) (w : List Move) (j : ℤ) (t : List Move) :
    MeasurableSet {ω | Apart ω i w j t} := by
  simp only [Apart,eventually_atTop,Set.ofPred_exists,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun B =>
    MeasurableSet.iInter fun _ =>
      (show MeasurableSet {r : History | ¬ Meets i w j t r} from
        MeasurableSet.of_discrete).preimage (measurable_pi_apply B)

theorem Apart.start {ω : Slice} (h : Apart ω i w j t)
    (hw : Segment ω i w) (ht : Segment ω j t) : i ≠ j := by
  obtain ⟨_,h₁,h₂,h₃⟩ := (h.and (hw.and ht)).exists
  rintro rfl
  exact h₁ (.start h₂ h₃)

theorem Apart.left (h : Apart (read y a c) i (w++f) j (t++g))
    (hm : Sound S y) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≤ b) (hbc : b ≤ c)
    (hf : Segment (read y b c) (endpoint i w) f)
    (hg : Segment (read y b c) (endpoint j t) g) : Apart (read y a b) i w j t := by
  filter_upwards [h,hf,hg] with B hn h₁ h₂ he
  rw [hm.mesh.append ha hb hc hab hbc] at hn
  exact hn (he.append h₁ h₂)

theorem Apart.right (h : Apart (read y a c) i (w++f) j (t++g))
    (hm : Sound S y) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≤ b) (hbc : b ≤ c)
    (hw : Segment (read y a b) i w) (ht : Segment (read y a b) j t) :
    Apart (read y b c) (endpoint i w) f (endpoint j t) g := by
  filter_upwards [h,hw,ht] with B hn h₁ h₂ he
  rw [hm.mesh.append ha hb hc hab hbc] at hn
  exact hn (he.prepend h₁ h₂)

theorem Adds.one (h : Adds y z) (hz : Regular z) (hw : Segment (read y a b) i w) :
    ∃ f, Segment (read z a b) i f ∧ Lift i w f := by
  obtain ⟨B,hB,hp⟩ := ((confined i w).and hw).exists
  obtain ⟨f,hf,hl⟩ := lift_single hp (h _ _ _)
  exact ⟨f,(hl.confines B hB).segment (hz.consistent _ _) hf,hl⟩

theorem Adds.pair (h : Adds y z) (hz : Regular z)
    (hw : Segment (read y a b) i w) (ht : Segment (read y a b) j t)
    (he : Apart (read y a b) i w j t) :
    ∃ f g, Segment (read z a b) i f ∧ Segment (read z a b) j g ∧
      Apart (read z a b) i f j g ∧ Lift i w f ∧ Lift j t g := by
  obtain ⟨B,h₁,h₂,h₃,h₄,h₅⟩ :=
    (hw.and (ht.and (he.and ((confined i w).and (confined j t))))).exists
  obtain ⟨f,g,hf,hg,hn,hl,hr⟩ := insert_pair h₁ h₂ h₃ (h _ _ _)
  have hi := hl.confines B h₄
  have hj := hr.confines B h₅
  refine ⟨f,g,hi.segment (hz.consistent _ _) hf,hj.segment (hz.consistent _ _) hg,?_,hl,hr⟩
  filter_upwards [eventually_ge_atTop B] with D hD hm
  apply hn
  rw [← hz.consistent a b B D hD]
  exact restrict_meets hm hi hj

theorem Apart.finish {ω : Slice} (h : Apart ω i w j t)
    (hw : Segment ω i w) (ht : Segment ω j t) : endpoint i w ≠ endpoint j t := by
  obtain ⟨r,h₁,h₂,h₃⟩ := (h.and (hw.and ht)).exists
  intro he
  exact h₁ ⟨_,[],w,[],t,[],_,(List.append_nil _).symm,(List.append_nil _).symm,
    (List.append_nil _).symm,h₂,h₃,he,rfl,.nil _,.nil _⟩

theorem Lift.earned_le (h : Lift i w f) (a b : ℝ) : earned a b w ≤ earned a b f :=
  sub_le_sub (Nat.cast_le.mpr h.gain) le_rfl

end Coarse

end Coordinates

end Response

end
end KPZ
