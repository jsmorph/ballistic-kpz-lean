module

public import KPZ.Geodesics.Laws.Theorem
public import KPZDirectedLandscape.Frozen.Defs.EvolveWedge
public import KPZDirectedLandscape.KPZFixedPoint.Recenter.WedgeCoordinates
import Mathlib.Data.Finset.Sort

@[expose] public section

namespace KPZ.Corner.Peaks

open MeasureTheory KPZDirectedLandscape KPZDirectedLandscape.TASEP
open KPZDirectedLandscape.KPZFixedPoint
noncomputable section

variable {k : ℕ}

def output (h : PackedWedge k) (t : Positive) (y : ℝ) (F : Field) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    h.height i + fieldAt F 0 t.val t.property (h.time 0 - h.time i) (y + h.time 0)

theorem output_le (h : PackedWedge k) (t : Positive) (y : ℝ) (F : Field) (b : ℝ) :
    output h t y F ≤ b ↔ ∀ i,
      h.height i + fieldAt F 0 t.val t.property (h.time 0 - h.time i) (y + h.time 0) ≤ b := by
  simp only [output,Finset.sup'_le_iff,Finset.mem_univ,true_implies]

@[fun_prop] theorem continuous_output (h : PackedWedge k) (t : Positive) (y : ℝ) :
    Continuous (output h t y) := by
  unfold output fieldAt
  fun_prop

theorem packed_time_zero (h : FiniteWedge) : (packedWedge h).time 0 = 0 := by
  apply sub_eq_zero.mpr
  exact (Finset.orderEmbOfFin_last
    (Nat.sub_add_cancel (Finset.card_pos.mpr h.nonempty)).symm (Nat.succ_pos _)).symm

theorem evolve_output (F : Field) (s t : ℝ) (hst : s < t) (h : FiniteWedge) (y : ℝ) :
    evolveWedge F h s t hst y =
      output (packedWedge h) ⟨t-s,sub_pos.mpr hst⟩ (y - h.sites.max' h.nonempty)
        (shiftField (h.sites.max' h.nonempty) s F) := by
  let M := h.sites.max' h.nonempty
  let hc := (Nat.sub_add_cancel (Finset.card_pos.mpr h.nonempty)).symm
  let e := h.sites.orderIsoOfFin hc
  have field (i : Fin (h.sites.card - 1 + 1)) :
      fieldAt (shiftField M s F) 0 (t-s) (sub_pos.mpr hst)
          (0 - (packedWedge h).time i) (y-M) =
        fieldAt F s t hst (e i.rev) y := by
    change F ⟨(0 - (M - (e i.rev : ℝ)) + M,0 + s,y - M + M,t - s + s),_⟩ = _
    simp [fieldAt]
  apply eq_of_forall_ge_iff
  intro b
  rw [output_le]
  simp only [evolveWedge,Finset.sup'_le_iff,Finset.mem_attach,true_implies,packed_time_zero,
    add_zero]
  constructor
  · intro he i
    rw [field]
    exact he (e i.rev)
  intro he x
  specialize he (e.symm x).rev
  rw [field] at he
  change h.height (e (e.symm x).rev.rev) + _ ≤ b at he
  simpa only [Fin.rev_rev,OrderIso.apply_symm_apply] using he

theorem evolve_event {r : ℕ} {Q : FieldLaw} (hQ : Geodesics.Laws.Limit Q)
    (s t : ℝ) (hst : s < t) (h : FiniteWedge) (ξ b : Fin r → ℝ) :
    (Q : Measure Field).real {F | ∀ j, evolveWedge F h s t hst (ξ j) ≤ b j} =
      (Q : Measure Field).real {F | ∀ j, output (packedWedge h) ⟨t-s,sub_pos.mpr hst⟩
        (ξ j - h.sites.max' h.nonempty) F ≤ b j} := by
  simp_rw [evolve_output]
  nth_rw 2 [← (hQ.translations (h.sites.max' h.nonempty) s).measureReal_preimage]
  · rfl
  apply MeasurableSet.nullMeasurableSet
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le (continuous_output _ _ _).measurable
    measurable_const

end
end KPZ.Corner.Peaks
