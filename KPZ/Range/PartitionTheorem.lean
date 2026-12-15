module

public import KPZ.Range.Residues

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Gain MarkedRows
open Classical

variable {s : ℝ≥0} {L M T : ℕ} {x y z a b c j d : ℤ} {R : ℝ}

theorem active_shift (hs : 2 ≤ spatialWidth s) (hT : 0 < T)
    (hx : |(x:ℝ)| ≤ T*spatialWidth s) (L : ℕ) (m : Fin M) :
    (blocks s L M T).active ((blocks s L M T).tag (x+column s m.val)) := by
  have h₀ := bin_step (b := x) (a := 0) hs (show 1 ≤ (T:ℝ) by exact_mod_cast hT)
    (by simpa using hx)
  simp only [Int.zero_ediv,Int.cast_zero,sub_zero] at h₀
  have h₁ : -(3*T:ℤ) ≤ x/size s ∧ x/size s ≤ (3*T:ℤ) := by
    exact_mod_cast abs_le.mp h₀
  have h₂ : (x+column s m.val) / size s / L ∈ zone L M T := by
    rw [column_bin hs]
    refine Finset.mem_image.mpr ⟨x/size s+m.val,Finset.mem_Icc.mpr ?_,rfl⟩
    omega
  simp [blocks,label,h₂]

theorem misses_bound (hs : 2 ≤ spatialWidth s) (hL : 0 < L) (hM : L ≤ M) (hT : 0 < T)
    (x : ℤ) (hR : 1 ≤ R) :
    ((Finset.univ.filter fun m : Fin M =>
      ¬(blocks s L M T).padded (x+column s m.val) R).card : ℝ) ≤
      M*24*(R/L+|(x:ℝ)|/(T*spatialWidth s)) := by
  have hw := zero_lt_two.trans_le hs
  by_cases hx : |(x:ℝ)| ≤ T*spatialWidth s
  · refine le_trans (count_bad hL hM hR (x/size s) _ ?_) ?_
    · intro m hm
      have hb := (Finset.mem_filter.mp hm).2
      have h₁ := active_shift hs hT hx L m
      obtain ⟨y,hy,he⟩ := not_forall.mp (fun h => hb ⟨h₁,h⟩) |>.imp fun y hy => not_imp.mp hy
      have h₂ := close_bin hs hR hy
      rw [column_bin hs] at h₂
      refine residue_bad hL h₂.1 h₂.2 ?_
      intro h₃
      apply he
      simp only [blocks,column_bin hs,h₃]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have h₁ : 1 ≤ |(x:ℝ)|/(T*spatialWidth s) :=
    (one_le_div (by positivity)).mpr (le_of_not_ge hx)
  have h₂ : 1 ≤ R/L+|(x:ℝ)|/(T*spatialWidth s) :=
    h₁.trans (le_add_of_nonneg_left (by positivity))
  refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
  rw [Finset.card_univ,Fintype.card_fin,mul_assoc]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_mul_of_one_le_of_one_le (by norm_num) h₂)

theorem partition (hs : 2 ≤ spatialWidth s) (hL : 0 < L) (hM : L ≤ M) (hT : 0 < T) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Nonempty K) (P : Partition s K),
      P.Fits L M T :=
  ⟨Blocks L M T,inferInstance,inferInstance,inferInstance,blocks s L M T,
    blocks_mem hs hL,blocks_near hs,fun x _ hR => hits_bound hs L M T x hR,
    fun k x _ hR => shifts_bound hs hL k x hR,fun x _ hR => misses_bound hs hL hM hT x hR⟩

end
end KPZ.Range
