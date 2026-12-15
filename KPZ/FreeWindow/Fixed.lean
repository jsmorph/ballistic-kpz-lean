module

public import KPZ.FreeWindow.Realize

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

open Response HeightMoments

variable {P : ℝ → List Move} {l : List Move} {z H : ℝ}

open scoped Exposure

def Fixed (w : ℝ → Slice) (b c R a d : ℝ) (Q : ℤ → List Move → Prop) :=
  ∃ i P, Trajectory w a d i P ∧ OnStrip b c 0 R a d (site i P) ∧ Q i (P d)

def observed (w : ℝ → Slice) (b c R a d : ℝ) (Q : ℤ → List Move → Prop) :=
  ∃ i l, Segment (read w a d) i l ∧ Q i l ∧ |(endpoint i l:ℝ)-(c+b*d)| ≤ R ∧
    ∀ q : ℚ, (q:ℝ) ∈ Ico a d →
    ∃ x y, l = x ++ y ∧ Segment (read w a q) i x ∧ |(endpoint i x:ℝ)-(c+b*q)| ≤ R

variable {Q : ℤ → List Move → Prop}

theorem observed_iff (hw : Regular w) (had : a ≤ d) :
    observed w b c R a d Q ↔ Fixed w b c R a d Q := by
  constructor
  · rintro ⟨i,l,hp,hq,hd,hr⟩
    obtain ⟨P,hP,rfl⟩ := realize hw had hp
    refine ⟨i,P,hP,?_,hq⟩
    rintro u ⟨ha,hu⟩
    rw [sub_zero]
    rcases hu.eq_or_lt with rfl|hu
    · exact hd
    by_contra! hlt
    have he : ∀ᶠ v in 𝓝[>] u, R < |(site i P u:ℝ)-(c+b*v)| :=
      (show Continuous (fun v : ℝ => |(site i P u:ℝ)-(c+b*v)|) by fun_prop).continuousAt.continuousWithinAt.eventually (lt_mem_nhds hlt)
    obtain ⟨v,hv,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((hw.right u {site i P u}).and (he.and (Ioo_mem_nhdsGT hu)))
    obtain ⟨q,hqu,hqv⟩ := exists_rat_btwn (show u < v from hv)
    obtain ⟨hs',he',_,hqd⟩ := hs (show (q:ℝ) ∈ Ioo u v from ⟨hqu,hqv⟩)
    obtain ⟨x,y,hy,hx,hb⟩ := hr q ⟨ha.trans hqu.le,hqd⟩
    obtain ⟨z,hz⟩ := hP.initial (ha.trans hqu.le) hqd.le
    have h₀ := segment_prefix_unique hx (hP.segment (ha.trans hqu.le) hqd.le) (hy.symm.trans hz)
    rw [h₀,hP.constant hw ha hqu.le hqd.le hs'] at hb
    exact he'.not_ge hb
  · rintro ⟨i,P,hp,hx,hq⟩
    simp only [OnStrip,sub_zero] at hx
    refine ⟨i,P d,hp.segment had le_rfl,hq,hx d ⟨had,le_rfl⟩,?_⟩
    rintro q ⟨ha,hd⟩
    obtain ⟨y,hy⟩ := hp.initial ha hd.le
    exact ⟨_,y,hy,hp.segment ha hd.le,hx q ⟨ha,hd.le⟩⟩

theorem measurable_observed (b c R a d : ℝ) (Q : ℤ → List Move → Prop) :
    MeasurableSet {ξ | observed (clocksAt ξ) b c R a d Q} := by
  simp only [observed,Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun l =>
    ((Segment.measurable _ _).preimage (BoxBounds.read_measurable _ _)).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
          MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
            (MeasurableSet.const _).inter
              (((Segment.measurable _ _).preimage (BoxBounds.read_measurable _ _)).inter
                (MeasurableSet.const _)))))

theorem measurable_fixed (had : a ≤ d) (b c R : ℝ) (Q : ℤ → List Move → Prop) :
    NullMeasurableSet {ξ | Fixed (clocksAt ξ) b c R a d Q} process :=
  (measurable_observed b c R a d Q).nullMeasurableSet.congr
    (eventuallyEqSet_iff.mpr (regular_history.mono fun _ hw => observed_iff hw had))

theorem measurable_confined (b K s : ℝ) (n : ℕ) :
    NullMeasurableSet {ξ | Confined b K s n (clocksAt ξ)} process :=
  measurable_fixed (Nat.cast_nonneg n) b 0 (8*s) (fun _ l => profile b*n-K*s < score l)

end
end KPZ.FreeWindow
