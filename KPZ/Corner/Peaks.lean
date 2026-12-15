module

public import KPZ.Corner.Peaks.Defs
import KPZDirectedLandscape.TASEP.Height.Counts

public section

namespace KPZ.Corner.Peaks

open KPZDirectedLandscape.TASEP
noncomputable section

variable {k : ℕ} (h : PackedWedge k) (ε : Positive)

theorem source_left (i : Fin (k+1)) :
    (count h ε : ℤ) + packedLeft h ε ≤ (source h ε i).1 := by
  have h₁ := source_diff h ε i
  have h₂ := source_sum h ε i
  unfold intercept packedHeightOffset at h₂
  have hl := packed_cone_le_initialHeight h ε (packedLeft h ε) i
  have hp := (packedLeft_lt_last h ε).le.trans (latticePeak_last_le h ε i)
  rw [abs_of_nonpos (sub_nonpos.mpr hp)] at hl
  omega

theorem source_le (i : Fin (k+1)) (x : Cell) :
    source h ε i ≤ x ↔
      intercept h ε - x.1 - x.2 ≤ latticePeakHeight h ε i -
        |x.1 - x.2 - latticePeak h ε i| := by
  have h₁ := source_diff h ε i
  have h₂ := source_sum h ε i
  rw [Prod.le_def,le_sub_comm,abs_le]
  omega

private theorem reached (x : Cell) :
    (∃ i, source h ε i ≤ x) ↔
      intercept h ε - x.1 - x.2 ≤ packedInitialHeight h ε (x.1 - x.2) := by
  constructor
  · rintro ⟨i,hi⟩
    exact ((source_le h ε i x).mp hi).trans (packed_cone_le_initialHeight h ε _ i)
  intro he
  obtain ⟨i,hi⟩ := packedInitialHeight_exists_cone h ε (x.1 - x.2)
  exact ⟨i,(source_le h ε i x).mpr (he.trans_eq hi)⟩

private theorem left_count (z : ℤ) :
    (Finset.univ.filter (fun j => (config h ε).val j < z)).card =
      ((packedSites h ε).filter (fun w => w < z)).card := by
  refine Finset.card_bij (fun i _ => (config h ε).val i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨configOfSites_mem _ i,(Finset.mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ e => (config h ε).property.injective e
  intro w hw
  obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hw
  have hr : w ∈ Set.range (config h ε).val := by
    change w ∈ Set.range (configOfSites (packedSites h ε)).val
    rw [range_configOfSites]
    exact hm
  obtain ⟨i,rfl⟩ := hr
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,rfl⟩

private theorem height_count (z : ℤ) (hz : packedLeft h ε ≤ z) :
    packedInitialHeight h ε z = intercept h ε - z -
      2 * ((Finset.univ.filter (fun j => z ≤ (config h ε).val j)).card : ℤ) := by
  rw [packedInitialHeight_eq_count h ε z hz,← left_count,intercept]
  have := packed_particle_prefix_card_add_left (config h ε) z
  omega

theorem configuration (x : Cell) (hx : x.2 < count h ε) :
    (config h ε).val ⟨x.2,hx⟩ + (x.2 : ℤ) + 1 ≤ x.1 ↔ ∃ i, source h ε i ≤ x := by
  let j : Fin (count h ε) := ⟨x.2,hx⟩
  by_cases hz : packedLeft h ε ≤ x.1 - x.2
  · rw [reached,height_count h ε _ hz]
    have he := packed_particle_prefix_card_ge_iff (config h ε) (x.1 - x.2) j
    dsimp [j] at he
    omega
  have hl := ((mem_packedSites h ε _).mp (configOfSites_mem (packedSites h ε) j)).1.1
  change packedLeft h ε ≤ (config h ε).val ⟨x.2,hx⟩ at hl
  refine iff_of_false (by omega) ?_
  rintro ⟨i,hi⟩
  have := (source_left h ε i).trans hi.1
  omega

end
end KPZ.Corner.Peaks
