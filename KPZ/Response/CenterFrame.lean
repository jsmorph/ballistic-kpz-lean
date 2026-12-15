module

public import KPZ.Response.CenterLaw
public import KPZ.Response.LocalWeights
public import KPZ.Response.ClippedBulk

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

def frame (N : ℝ≥0) (h : ℕ) (p : Sample) : CutFrame :=
  let s := p.1.2
  let ξ := field p.1.1 p.2
  ((ξ (-s,-h),ξ (-h,0)),(ξ (0,h),ξ (h,(N:ℝ)-s)))

def fits (N : ℝ≥0) (h : ℕ) (c : Center) : Prop := (h:ℝ) ≤ c.2 ∧ (h:ℝ) ≤ (N:ℝ)-c.2

def cylinder (h R : ℕ) : Set Tile :=
  {i | -(h:ℤ) ≤ i.1 ∧ i.1 < h ∧ i.2 ∈ window 0 R}

@[fun_prop] theorem frame_measurable (N : ℝ≥0) (h : ℕ) : Measurable (frame N h) := by
  unfold frame
  dsimp only
  fun_prop

theorem fits_measurable (N : ℝ≥0) (h : ℕ) : MeasurableSet {c | fits N h c} :=
  (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le
    measurable_const (measurable_const.sub measurable_snd))

theorem frame_slices (N : ℝ≥0) (h : ℕ) :
    ∀ᵐ p ∂markedLaw N, fits N h p.1 → (frame N h p).slices = cuts N p := by
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (ae_of_all _ fun c => ?_)
  · simp only [imp_iff_not_or,Set.ofPred_or]
    exact ((fits_measurable N h).preimage measurable_fst).compl.union
      (measurableSet_eq_fun (CutFrame.measurable_slices.comp (frame_measurable _ _))
        (cuts_measurable _))
  · by_cases hc : fits N h c
    · filter_upwards [(field_law c.1).quasiMeasurePreserving.ae
        (concat (neg_le_neg hc.1) (neg_nonpos.mpr (Nat.cast_nonneg h))),
        (field_law c.1).quasiMeasurePreserving.ae (concat (Nat.cast_nonneg h) hc.2)]
        with y h₁ h₂ _
      exact Prod.ext h₁.symm h₂.symm
    exact ae_of_all _ fun _ h => (hc h).elim

private theorem coherent (s t u : Center → ℝ) (hs : Measurable s) (ht : Measurable t)
    (hu : Measurable u) (N : ℝ≥0) :
    ∀ᵐ p ∂markedLaw N, Marks.Coherent
      (field p.1.1 p.2 (s p.1,t p.1),field p.1.1 p.2 (t p.1,u p.1)) := by
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (ae_of_all _ fun c => ?_)
  · exact Marks.measurable_coherent.preimage (by fun_prop)
  · exact (field_law c.1).quasiMeasurePreserving.ae
      ((cut_consistent (s c) (t c)).and (cut_consistent (t c) (u c)))

theorem frame_valid (N : ℝ≥0) (h : ℕ) :
    ∀ᵐ p ∂markedLaw N, fits N h p.1 → (frame N h p).Valid := by
  filter_upwards [coherent (fun c => -c.2) (fun _ => -h) (fun _ => 0) (by fun_prop)
      measurable_const measurable_const N,coherent (fun _ => 0) (fun _ => h)
      (fun c => (N:ℝ)-c.2) measurable_const measurable_const (by fun_prop) N,
      frame_slices N h,Experiment.site_marked (site_law N)] with p h₁ h₂ he hm hp
  have hh : Marks.Marked (frame N h p).slices := by rw [he hp]; exact hm
  exact ⟨⟨h₁.1,h₁.2,hh.legal.left⟩,⟨h₂.1,h₂.2,hh.legal.right⟩,hh⟩

theorem field_window (z : ℤ) (R : ℕ) (s t : ℝ) (y : Input) :
    field z y (s,t) (window z R) = (read y s t (window 0 R)).map (Equiv.addRight z) := by
  have he : boxes (Equiv.addRight z).symm (window z R) = window 0 R := by
    ext i
    simp [boxes,Finset.mem_map_equiv]
  rw [field,spaceMap,relabel,he]
  rfl

theorem matching_window {h R : ℕ} {u v : Input} {s t : ℝ}
    (he : Set.EqOn u v (cylinder h R)) (hs : -(h:ℝ) ≤ s) (ht : t ≤ h) (z b : ℤ) :
    field b v (s,t) (window b R) =
      (field z u (s,t) (window z R)).map (Equiv.addRight (b-z)) := by
  have hl := Int.floor_mono hs
  have hr := Int.ceil_mono ht
  rw [Int.floor_neg,Int.ceil_natCast] at hl
  rw [Int.ceil_natCast] at hr
  have hw : read u s t (window 0 R) = read v s t (window 0 R) :=
    local_read fun _ hm hn _ hx => he ⟨hl.trans hm,hn.trans_le hr,hx⟩
  rw [field_window,field_window,hw,List.map_map]
  exact congrArg (fun f => List.map f (read v s t (window 0 R)))
    (funext fun i => by simp)

theorem frame_interior (N : ℝ≥0) {h R : ℕ} {p q : Sample}
    (he : Set.EqOn p.2 q.2 (cylinder h R)) :
    (frame N h p).Interior (frame N h q) p.1.1 (q.1.1-p.1.1) R := by
  unfold CutFrame.Interior
  rw [add_sub_cancel]
  exact ⟨matching_window he le_rfl (Nat.cast_nonneg _) _ _,
    matching_window he (neg_nonpos.mpr (Nat.cast_nonneg _)) le_rfl _ _⟩

end Coordinates

end Response

end
end KPZ
