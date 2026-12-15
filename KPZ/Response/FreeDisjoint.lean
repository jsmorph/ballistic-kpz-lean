module

public import KPZ.Response.FreeSegment
public import KPZ.Response.CenterFrame

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

/-- The two witnesses can vary as the thresholds approach their limits. -/
def paired (s t : ℝ) (B C : Box) (H M : ℝ) : Set Input :=
  ⋂ n : ℕ, Rings.pieces (relaxed s t B (lower H n) ×ˢ relaxed s t C (lower M n))

variable {s t H M : ℝ} {B C D : Box}

theorem rect_mono (h : B ⊆ D) : rectangle s t B ⊆ rectangle s t D :=
  fun _ he => ⟨he.1,he.2.1,h he.2.2⟩

theorem paired_depends (hst : s ≤ t) (hB : B ⊆ D) (hC : C ⊆ D) :
    Depends (rectangle s t D) (paired s t B C H M) :=
  Depends.iInter fun _ => Rings.pieces_depends
    ((relaxed_depends hst).mono (rect_mono hB))
    ((relaxed_depends hst).mono (rect_mono hC))

theorem paired_bound (s t : ℝ) (B C : Box) (H M : ℝ) :
    law.real (paired s t B C H M) ≤ law.real (high s t B H) * law.real (high s t C M) := by
  rw [Measure.real,Measure.real,Measure.real,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) ?_
  apply ge_of_tendsto (ENNReal.Tendsto.mul (high_tendsto s t B H)
    (Or.inr (measure_ne_top _ _)) (high_tendsto s t C M) (Or.inr (measure_ne_top _ _)))
  exact Eventually.of_forall fun n => (measure_mono (Set.iInter_subset _ n)).trans
    (Rings.bk relaxed_increasing relaxed_increasing)

private theorem gain_shift {z c : ℤ} {R : ℕ} {r : History} (h : r ∈ gain (window c R) M) :
    r.map (Equiv.addRight z) ∈ gain (window (c+z) R) M := by
  obtain ⟨x,w,hw,hx,he,hs⟩ := h
  exact ⟨x+z,w,hw.shift z,by simpa [mem_window] using hx,
    by simpa [endpoint_shift,mem_window] using he,hs⟩

private theorem field_segments (z : ℤ) (R : ℕ) (y : Input) :
    field z y ∈ segments s t (window z R) H ↔ timeline y ∈ segments s t (window 0 R) H := by
  simp only [segments,Set.mem_ofPred_eq]
  refine exists_congr fun a => exists_congr fun b => and_congr_right fun _ => ?_
  rw [field_window]
  constructor
  · intro h
    have he := gain_shift (z := -z) h
    have hi : ⇑(Equiv.addRight (-z)) ∘ ⇑(Equiv.addRight z) = id := by
      funext i
      exact add_neg_cancel_right i z
    simpa only [List.map_map,hi,List.map_id_fun,add_neg_cancel,id_eq,timeline] using he
  · intro h
    simpa only [zero_add,timeline] using gain_shift (z := z) h

theorem high_shift (s t : ℝ) (z : ℤ) (R : ℕ) (H : ℝ) :
    law (high s t (window z R) H) = law (high s t (window 0 R) H) := by
  apply tendsto_nhds_unique (high_tendsto s t (window z R) H)
  apply (high_tendsto s t (window 0 R) H).congr'
  refine Eventually.of_forall fun n => ?_
  have he : field z ⁻¹' segments s t (window z R) (lower H n) =
      relaxed s t (window 0 R) (lower H n) := Set.ext (field_segments z R)
  dsimp only
  rw [← he,(field_law z).measure_preimage segments_measurable.nullMeasurableSet,
    relaxed,timeline_law.measure_preimage segments_measurable.nullMeasurableSet]

theorem high_shift_real (s t : ℝ) (z : ℤ) (R : ℕ) (H : ℝ) :
    law.real (high s t (window z R) H) = law.real (high s t (window 0 R) H) :=
  congrArg ENNReal.toReal (high_shift _ _ _ _ _)

variable {J : Type} [Fintype J]

def separated (s t : ℝ) (z : J → ℤ) (R : ℕ) (H : ℝ) : Set Input :=
  ⋃ j : J × J, paired s t (window (z j.1) R) (window (z j.2) R) H H

/-- Free-time disjoint occurrence in any two of a finite family of translates. -/
theorem separated_cover (hst : s ≤ t) {z : J → ℤ} {R : ℕ}
    (h : ∀ j, window (z j) R ⊆ D) (c : ℤ) (H : ℝ) :
    ∃ E, separated s t z R H ⊆ E ∧ MeasurableSet E ∧ Depends (rectangle s t D) E ∧
      law.real E ≤ (Fintype.card J : ℝ)^2 * law.real (high s t (window c R) H)^2 := by
  have hd : Depends (rectangle s t D) (separated s t z R H) :=
    Depends.iUnion fun j => paired_depends hst (h j.1) (h j.2)
  obtain ⟨E,hE,hm,he,hμ⟩ := hd.cover
  refine ⟨E,hE,hm,he,?_⟩
  rw [show law.real E = law.real (separated s t z R H) from congrArg ENNReal.toReal hμ,
    separated]
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _ : J × J, law.real (high s t (window c R) H)^2 := by
      refine Finset.sum_le_sum fun j _ => (paired_bound _ _ _ _ _ _).trans ?_
      rw [high_shift_real,high_shift_real s t (z j.2),high_shift_real s t c,sq]
    _ = _ := by simp [sq]

end Band

end Coordinates

end Response

end
end KPZ
