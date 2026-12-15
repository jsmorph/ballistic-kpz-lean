module

public import KPZ.Corner.Packed.Defs
public import KPZ.Corner.Rectangle
import KPZDirectedLandscape.TASEP.Height.Counts2

@[expose] public section

namespace KPZ.Corner

open KPZDirectedLandscape.TASEP
open scoped NNReal
noncomputable section

theorem packed_sites (ε : Positive) :
    packedSites packed ε = Finset.Ico (packedLeft packed ε) 0 := by
  ext z
  rw [mem_packedSites,Finset.mem_Ico,initial_height,initial_height]
  refine and_iff_left_of_imp fun hz => ?_
  rw [abs_of_nonpos hz.2.le,abs_of_nonpos (show z+1 ≤ 0 by omega)]
  omega

theorem width_eq (ε : Positive) : (width ε : ℤ) = -packedLeft packed ε := by
  rw [width,packed_sites,Int.card_Ico_of_le _ _ (packedLeft_lt_zero packed ε).le,zero_sub]

theorem width_pos (ε : Positive) : 0 < width ε := by
  have := width_eq ε
  have := packedLeft_lt_zero packed ε
  omega

theorem start_val (ε : Positive) (i : Fin (width ε)) :
    (start ε).val i = -(i.val : ℤ) - 1 := by
  have bounds (j : Fin (width ε)) :
      packedLeft packed ε ≤ (start ε).val j ∧ (start ε).val j < 0 :=
    ((mem_packedSites packed ε _).mp (configOfSites_mem _ j)).1
  let a : Fin (width ε) := ⟨0,width_pos ε⟩
  let b : Fin (width ε) := ⟨width ε-1,by have := width_pos ε; omega⟩
  have ha : (start ε).val i + i.val ≤ (start ε).val a + a.val :=
    displacement_antitone (start ε) (show a ≤ i from Nat.zero_le _)
  have hb : (start ε).val b + b.val ≤ (start ε).val i + i.val :=
    displacement_antitone (start ε) (show i ≤ b by rw [Fin.le_def]; dsimp [b]; omega)
  have hn := width_eq ε
  have h₀ := (bounds a).2
  have h₁ := (bounds b).1
  have : a.val = 0 := rfl
  have : b.val = width ε - 1 := rfl
  omega

theorem packed_rectangle {r : ℕ} (ε t : Positive) (ξ b : Fin r → ℝ)
    (h : ∀ i, 0 < observationLabel packed ε t (ξ i) (b i) ∧
      observationLabel packed ε t (ξ i) (b i) ≤ (width ε : ℤ) ∧
      0 < observationLabel packed ε t (ξ i) (b i) + latticeObservation packed ε (ξ i)) :
    packedCdf packed ε t ξ b =
      particleProb (start ε)
        (rectangle (fun i => idxM ε t (ξ i) (b i)) (fun i => idxK ε t (ξ i) (b i)))
        (2*t.val/(ε.val * Real.sqrt ε.val)) := by
  let m i := idxM ε t (ξ i) (b i)
  let k i := idxK ε t (ξ i) (b i)
  have hk (i) : k i < width ε := by
    obtain ⟨hp,hl,_⟩ := h i
    unfold k idxK
    omega
  have he : {z : Config (width ε) | ∀ i, packedHeight packed ε t z (ξ i) ≤ b i} =
      particleEvent (width ε) (rectangle m k) := by
    ext z
    rw [Set.mem_ofPred_eq,particle_rectangle m k hk]
    refine forall_congr' fun i => ?_
    obtain ⟨hp,_,hs⟩ := h i
    have h₁ : (k i : ℤ) + 1 = observationLabel packed ε t (ξ i) (b i) := by
      unfold k idxK
      omega
    have h₂ : (m i : ℤ) - k i = latticeObservation packed ε (ξ i) := by
      unfold m idxM
      omega
    rw [h₂]
    exact packed_height_le_iff packed ε t (ξ i) (b i) z ⟨k i,hk i⟩ h₁
  let d : ℝ≥0 := ⟨2*t.val/(ε.val * Real.sqrt ε.val),
    div_nonneg (mul_nonneg (by norm_num) t.property.le)
      (mul_nonneg ε.property.le (Real.sqrt_nonneg _))⟩
  have hd : (2*t.val/(ε.val * Real.sqrt ε.val)).toNNReal = d :=
    Subtype.ext (Real.coe_toNNReal _ d.property)
  rw [particleProb,hd,← he]
  rfl

end
end KPZ.Corner
