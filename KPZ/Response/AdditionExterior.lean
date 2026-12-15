module

public import KPZ.Response.IntervalExterior

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

variable {A : Set Timeline} {S : Set Tile} {a b u v H : ℝ} {D : Box}

theorem Addition.pos {E : Set Input} (d : Addition S E) : law E ≠ 0 := by
  intro h
  have he : ProbabilityTheory.cond law E = 0 := cond_eq_zero.mpr (Or.inr h)
  have ht := d.localLaw.measure_preimage MeasurableSet.univ.nullMeasurableSet
  simp [he] at ht

theorem InBand.cond_slice (h : InBand u v A) (hm : MeasurableSet A)
    (hp : law (timeline ⁻¹' A) ≠ 0) (hab : a < b) (ht : b ≤ u ∨ v ≤ a)
    {E : Set Slice} (hE : MeasurableSet E) :
    let R := {y | read y a b ∈ E}
    ProbabilityTheory.cond law (timeline ⁻¹' A) R = law R := by
  let T := {ρ : Timeline | ρ (a,b) ∈ E}
  have he : MeasurableSet T := hE.preimage (measurable_pi_apply _)
  have hi : process (T ∩ A) = process T * process A :=
    ht.elim (fun hb => h.left hm hab hb hE) (fun ha => h.right hm hab ha hE)
  have hj : law (timeline ⁻¹' T ∩ timeline ⁻¹' A) = law (timeline ⁻¹' T) * law (timeline ⁻¹' A) := by
    rw [← Set.preimage_inter,timeline_law.measure_preimage (he.inter hm).nullMeasurableSet,
      timeline_law.measure_preimage hm.nullMeasurableSet,
      timeline_law.measure_preimage he.nullMeasurableSet,hi]
  change ProbabilityTheory.cond law (timeline ⁻¹' A) (timeline ⁻¹' T) = law (timeline ⁻¹' T)
  rw [cond_apply (hm.preimage measurable_timeline),Set.inter_comm,hj,mul_comm (law _),
    ENNReal.inv_mul_cancel_left hp (measure_ne_top _ _)]

theorem Addition.exterior {G : Set Input} (d : Addition S G) (eq : G = timeline ⁻¹' A)
    (h : InBand u v A) (hm : MeasurableSet A) (hab : a < b) (ht : b ≤ u ∨ v ≤ a) :
    ∀ᵐ p ∂law.prod noiseLaw, read p.1 a b = read (d.act p) a b := by
  subst G
  have hf : MeasurePreserving Prod.fst (law.prod noiseLaw) law := measurePreserving_fst
  have he (B : Box) (n : ℕ) :
      {p : Input × Noise | n ≤ (read p.1 a b B).length} =ᵐ[law.prod noiseLaw]
        {p : Input × Noise | n ≤ (read (d.act p) a b B).length} := by
    let E := {ω : Slice | n ≤ (ω B).length}
    have hE : MeasurableSet E := by
      exact (show MeasurableSet {r : History | n ≤ r.length} from
        MeasurableSet.of_discrete).preimage (measurable_pi_apply B)
    let R := {y | read y a b ∈ E}
    have hr : MeasurableSet R := hE.preimage ((measurable_pi_apply (a,b)).comp measurable_timeline)
    change Prod.fst ⁻¹' R =ᵐ[law.prod noiseLaw] d.act ⁻¹' R
    refine ae_eq_of_ae_subset_of_measure_ge ?_ ?_
      (hr.preimage measurable_fst).nullMeasurableSet (measure_ne_top _ _)
    · filter_upwards [d.ordered] with p hp hn using Nat.le_trans hn (hp a b B).length_le
    · rw [hf.measure_preimage hr.nullMeasurableSet,
        d.localLaw.measure_preimage hr.nullMeasurableSet]
      exact (h.cond_slice hm d.pos hab ht hE).le
  have hg := ae_all_iff.mpr fun B => ae_all_iff.mpr (he B)
  filter_upwards [d.ordered,hg] with p hp hq
  funext B
  exact (hp a b B).eq_of_length_le ((hq B _).mpr le_rfl)

theorem Band.inBand (huv : u ≤ v) : InBand u v (Band.segments u v D H) := by
  intro ρ σ h
  have hp (q : ℚ) : project u v q ∈ Set.Icc u v :=
    ⟨le_max_left _ _,max_le huv (min_le_left _ _)⟩
  simp only [segments,Set.mem_ofPred_eq]
  refine exists_congr fun c => exists_congr fun d => and_congr_right fun _ => ?_
  rw [h _ (hp c) _ (hp d)]

theorem Addition.high_exterior (d : Addition S (Band.high u v D H))
    (huv : u ≤ v) (hab : a < b) (ht : b ≤ u ∨ v ≤ a) :
    ∀ᵐ p ∂law.prod noiseLaw, read p.1 a b = read (d.act p) a b := by
  let A := ⋂ n : ℕ, Band.segments u v D (Band.lower H n)
  have he : Band.high u v D H = timeline ⁻¹' A :=
    (Set.preimage_iInter ..).symm
  refine d.exterior (u := u) (v := v) he ?_
    (MeasurableSet.iInter fun _ => Band.segments_measurable) hab ht
  unfold A
  intro ρ σ he
  simp only [Set.mem_iInter]
  exact forall_congr' fun _ => Band.inBand huv he

theorem Addition.high_exterior_ae (d : Addition S (Band.high u v D H))
    (huv : u ≤ v) {T : Set ℝ} (hT : T.Countable) :
    ∀ᵐ p ∂law.prod noiseLaw, ∀ a ∈ T, ∀ b ∈ T,
      a < b → b ≤ u ∨ v ≤ a → read p.1 a b = read (d.act p) a b :=
  (ae_ball_iff hT).mpr fun _ _ => (ae_ball_iff hT).mpr fun _ _ =>
    ae_all_iff.mpr fun hab => ae_all_iff.mpr fun ht => d.high_exterior huv hab ht

theorem Addition.disjoint {G : Set Input} (d : Addition (rectangle u v D) G)
    {B : Box} (h : Disjoint B D) (p : Input × Noise) (a b : ℝ) :
    read p.1 a b B = read (d.act p) a b B :=
  local_read fun i _ _ x hx => d.support p.1 p.2
    (show (i,x) ∈ (rectangle u v D)ᶜ from
      fun he => Finset.disjoint_left.mp h hx he.2.2)

end Coordinates

end Response

end
end KPZ
