module

public import KPZ.AiryOne.Reflection.Grid

@[expose] public section

namespace KPZ.AiryOne.Reflection

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open scoped Classical NNReal ENNReal
noncomputable section

open KPZDirectedLandscape KPZDirectedLandscape.KPZFixedPoint

variable {n : ℕ} {left : Bool} {x y z : ℝ}

theorem side_mem (left : Bool) (hx : x ∈ (flat n).sites) :
    sideDistance left x ∈ (flat n).sites := by
  cases left
  · exact hx
  exact support_neg hx

theorem spacing (hx : x ∈ (flat n).sites) (hy : y ∈ (flat n).sites) (hxy : x < y) :
    x ≤ y - 1/radius n := by
  obtain ⟨i,_,rfl⟩ := mem_sites.mp hx
  obtain ⟨j,_,rfl⟩ := mem_sites.mp hy
  rw [div_lt_div_iff_of_pos_right (radius_pos n)] at hxy
  rw [← sub_div,div_le_div_iff_of_pos_right (radius_pos n)]
  have h : i < j := by exact_mod_cast hxy
  exact_mod_cast (show i ≤ j-1 by omega)

theorem predecessor (hx : x ∈ (flat n).sites) (h : 0 < x) :
    x - 1/radius n ∈ (flat n).sites := by
  have he := sub_nonneg.mpr (show 1/radius n ≤ x from by
    linarith only [spacing (support_zero n) hx h])
  obtain ⟨i,hi,rfl⟩ := mem_sites.mp hx
  rw [← sub_div] at he ⊢
  refine mem_sites.mpr ⟨i-1,?_,by push_cast; rfl⟩
  have hh : 0 ≤ (i:ℝ) - 1 := by
    rw [le_div_iff₀ (radius_pos n),zero_mul] at he
    exact he
  push_cast
  rw [abs_of_nonneg hh]
  linarith only [hi,le_abs_self (i:ℝ)]

theorem previous (i : (flat n).sites) (hi : 0 < sideDistance left i) :
    ∃ j : (flat n).sites, 0 ≤ sideDistance left j ∧
      sideDistance left j = sideDistance left i - 1/radius n := by
  have hm := side_mem left i.prop
  let y := sideDistance left i - 1/radius n
  have he : sideDistance left (sideDistance left y) = y := by cases left <;> simp [sideDistance]
  refine ⟨⟨_,side_mem left (predecessor hm hi)⟩,?_,he⟩
  rw [show sideDistance left _ = y from he]
  exact spacing (support_zero n) hm hi

theorem grid_mem (i : wedgeGrid (flat n)) : i.val ∈ (flat n).sites :=
  (grid_eq n) ▸ i.property

theorem terminal_abs (n : ℕ) (left : Bool) :
    |(scatterTerminalSite (flat n) left : ℝ)| = radius n := by
  have he := scatterTerminalSite_distance (flat n) left
  rw [wedge_radius] at he
  exact (abs_eq_scatterSideDistance left _ (he.symm ▸ (radius_pos n).le)).trans he

theorem single_step (w : wedgeGrid (flat n) → ℝ) {i j : (flat n).sites}
    (hj : 0 ≤ sideDistance left j) (he : sideDistance left j = sideDistance left i - 1/radius n) :
    gridBrownian _ w (scatterSite (flat n) i) - gridBrownian _ w (scatterSite (flat n) j) =
      w (scatterSite (flat n) i) := by
  let l := scatterSite (flat n) i
  let k := scatterSite (flat n) j
  have hp : 0 < 1/radius n := by exact one_div_pos.mpr (radius_pos n)
  have hji : sideDistance left k < sideDistance left l := he.trans_lt (sub_lt_self _ hp)
  have hi : 0 < sideDistance left l := lt_of_le_of_lt hj hji
  change gridBrownian _ w l - gridBrownian _ w k = w l
  have hk : 0 ≤ sideDistance left k := hj
  unfold gridBrownian
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single l]
  · simp only [scatterCell_condition left _ _ hi.le,scatterCell_condition left _ _ hk]
    simp [hi,hji.not_ge]
  · intro u _ hne
    have hs : sideDistance left u ≤ sideDistance left l ↔
        sideDistance left u ≤ sideDistance left k := by
      refine ⟨fun h => ?_,fun h => h.trans hji.le⟩
      have hh : sideDistance left u ≠ sideDistance left l := by
        intro hu
        apply hne
        apply Subtype.ext
        cases left
        · exact hu
        exact neg_injective hu
      change _ ≤ sideDistance left j
      rw [he]
      exact spacing (side_mem left (grid_mem u)) (side_mem left i.prop) (lt_of_le_of_ne h hh)
    change (if 0 < (l:ℝ)*u ∧ |(u:ℝ)| ≤ |(l:ℝ)| then w u else 0) -
      (if 0 < (k:ℝ)*u ∧ |(u:ℝ)| ≤ |(k:ℝ)| then w u else 0) = 0
    simp only [scatterCell_condition left _ _ hi.le,scatterCell_condition left _ _ hk,hs,sub_self]
  simp

end
end KPZ.AiryOne.Reflection
