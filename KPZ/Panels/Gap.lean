module

public import KPZ.Panels.LongDet

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

variable {c : Setup} {X : ℤ → ℤ} {J P a b N T i : ℕ} {M : ℝ} {ω : Inputs}

theorem maximum_gap (c : Setup) (X : ℤ → ℤ) (M : ℝ) (hab : a ≤ b) :
    ∃ x ∈ segment c X a b, ∃ y ∈ segment c X a b,
      excess M (segment c X a b) = speedGap M x y := by
  let S := segment c X a b
  let U := insert 0 ((S ×ˢ S).image fun p => speedGap M p.1 p.2)
  have hU : U.Nonempty := Finset.insert_nonempty _ _
  obtain ⟨r,hr,he⟩ := Finset.exists_mem_eq_sup' hU id
  change excess M S = r at he
  rcases Finset.mem_insert.mp hr with rfl|hx
  · exact ⟨sample c X a,sample_mem le_rfl hab,sample c X a,sample_mem le_rfl hab,
      he.trans (by simp [speedGap])⟩
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨x,(Finset.mem_product.mp hxy).1,y,(Finset.mem_product.mp hxy).2,he⟩

theorem maximum_times (c : Setup) (X : ℤ → ℤ) (M : ℝ) (hab : a ≤ b) :
    ∃ l t, layer c a ≤ l ∧ l ≤ t ∧ t ≤ layer c b ∧
      excess M (segment c X a b) = |(colPath c X t:ℝ)-colPath c X l| -
        M*((moment c t:ℝ)-moment c l) := by
  obtain ⟨x,hx,y,hy,he⟩ := maximum_gap c X M hab
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hl
  obtain ⟨h₃,h₄⟩ := Finset.mem_Icc.mp ht
  change excess M (segment c X a b) = |(colPath c X t:ℝ)-colPath c X l| -
    M*|(moment c t:ℝ)-moment c l| at he
  rcases le_total l t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr (moment_mono c h)))] at he
    exact ⟨l,t,h₁,h,h₄,he⟩
  rw [abs_sub_comm,abs_sub_comm (moment c t:ℝ),
    abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr (moment_mono c h)))] at he
  exact ⟨t,l,h₃,h,h₂,he⟩

theorem gap_bounded (c : Setup) (hx : steps X) (hm : 0 ≤ M)
    (hab : a ≤ b) (ht : b ≤ a+T) :
    excess M (segment c X a b) ≤ T*c.f.layers := by
  obtain ⟨l,t,h₁,h₂,h₃,he⟩ := maximum_times c X M hab
  rw [he]
  apply (sub_le_self _ (mul_nonneg hm
    (sub_nonneg.mpr (Int.cast_le.mpr (moment_mono c h₂))))).trans
  have h₄ := (layer_mono c).monotone ht
  rw [show layer c (a+T) = layer c a + T*c.f.layers by simp [layer,add_mul]] at h₄
  exact_mod_cast (distance_steps (col_steps c hx) h₂).trans
    (show t-l ≤ T*(c.f.layers:ℤ) by omega)

def blockGap (c : Setup) (X : ℤ → ℤ) (M : ℝ) (T i : ℕ) :=
  excess M (segment c X ((i+1)*T) ((i+2)*T))

theorem middle_excess (c : Setup) (hx : steps X) (hm : 0 ≤ M)
    (ht : 0 < T) (hn : 4*T ≤ N) :
    totalExcess c X M N T ≤
      ∑ i ∈ Finset.range (blocks N T), blockGap c X M T i + 4*T*c.f.layers := by
  let g (i : ℕ) := excess M (segment c X (i*T) (min ((i+1)*T) N))
  have h₁ (i : ℕ) : g i ≤ T*c.f.layers := by
    by_cases hi : i*T ≤ N
    · apply gap_bounded c hx hm (le_min (Nat.mul_le_mul_right _ (Nat.le_succ i)) hi)
      rw [Nat.succ_mul]
      exact min_le_left _ _
    have he : segment c X (i*T) (min ((i+1)*T) N) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x h
      have := segment_rows h
      omega
    unfold g
    rw [he]
    exact excess_le (by positivity) (by simp)
  have h₂ := middle_sum g (blocks N T) 1 3 h₁
  have he : blocks N T+1+3 = N/T+1 := by have := blocks_trim ht hn; omega
  have hu (i) (hi : i ∈ Finset.range (blocks N T)) : g (i+1) = blockGap c X M T i := by
    have hv := blocks_four (Finset.mem_range.mp hi)
    have hj := (Nat.le_div_iff_mul_le ht).mp (show i+2 ≤ N/T by omega)
    unfold g blockGap
    rw [min_eq_left hj]
  rw [he,Finset.sum_congr rfl hu] at h₂
  exact h₂.trans_eq (by push_cast; ring)

theorem gap_contacts (hs : Spacing J P) (ω : Inputs) (hx : steps X) (hm : 0 ≤ M)
    (ht : 4*J < T) (hi : i < blocks N T) (c : Setup) :
    ∃ a b, Active c P ω X N a ∧ Active c P ω X N b ∧
      a.point.height ≤ b.point.height ∧ i*T+2*J < index c a ∧ index c b < (i+3)*T ∧
      blockGap c X M T i ≤ travel c a b - M*((index c b:ℝ)-index c a) + 4*(1+M)*J := by
  obtain ⟨l,t,h₁,h₂,h₃,he⟩ := maximum_times c X M
    (a := (i+1)*T) (b := (i+2)*T) (Nat.mul_le_mul_right _ (by omega))
  have h₄ := moment_mono c h₁
  have h₅ := moment_mono c h₃
  rw [moment_layer,Nat.succ_mul] at h₄
  rw [moment_layer,Nat.add_mul] at h₅
  have h₆ := blocks_end hi
  rw [Nat.add_mul] at h₆
  obtain ⟨a,b,ha,hb,ha',hb',h₇,h₈,h₉,h₁₀⟩ :=
    enclose hs ω hx (c := c) (N := N) h₂ (by omega) (by omega)
  rw [← ha.row] at h₇
  rw [← hb.row] at h₈
  refine ⟨a,b,ha,hb,by omega,by omega,by rw [Nat.add_mul]; omega,?_⟩
  have htime : (index c b:ℝ)-index c a ≤ (moment c t:ℝ)-moment c l + 4*J := by
    exact_mod_cast (show (index c b:ℤ)-index c a ≤ moment c t-moment c l + 4*J by omega)
  rw [blockGap,he]
  linarith only [travel_error h₉ h₁₀,mul_le_mul_of_nonneg_left htime hm]

end
end KPZ.Panels
