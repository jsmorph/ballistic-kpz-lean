module

public import KPZ.Response.Contact
public import KPZ.Response.FreeDifference

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Fields Calibration

variable {t N : ℝ≥0} {A H E B : ℝ} {R : ℕ} {x v : ℤ} {ξ : Timeline}

theorem FreeCut.shift (ht : 0 < t) (h : FreeCut t N H (spaceMap (Equiv.addRight x) ξ))
    (hv : FreeEnd x v (ξ (0,N))) :
    ∃ y : ℤ, ∃ k l, |(y:ℝ)| ≤ |(x:ℝ)| + H*(maxSpeed*spatialWidth t) ∧
      passageScore x y (ξ (0,t)) = ↑(k:ℕ) ∧ passageScore y v (ξ (t,N)) = ↑(l:ℕ) ∧
      seed x (ξ (0,N)) ≤ k+l := by
  have hv' : FreeEnd 0 (v-x) (spaceMap (Equiv.addRight x) ξ (0,N)) := by
    simpa [FreeEnd,spaceMap,seed_shift,score_shift] using hv
  obtain ⟨y,k,l,hy,hk,hl,he⟩ := h _ hv'
  simp only [spaceMap,score_shift,seed_shift,zero_add,sub_add_cancel] at hk hl he
  refine ⟨y+x,k,l,?_,hk,hl,he⟩
  rw [Int.cast_add,add_comm]
  apply (abs_add_le _ _).trans
  rw [← radius_mul ht y]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hy
    (mul_pos maxSpeed_pos (spatialWidth_pos ht)).le)

private theorem replace_prefix (ht : 0 < t) (hN : t ≤ N) (hH : 0 ≤ H)
    (hx : |(x:ℝ)| + H*(maxSpeed*spatialWidth t) ≤ A) (hE : 4*E ≤ B) :
    ∀ᵐ ξ ∂process, NearMeeting t N B ξ → Window t A E (ξ (0,t)) →
      FreeCut t N H ξ → FreeCut t N H (spaceMap (Equiv.addRight x) ξ) →
      ∀ w v, LastEnd 0 w (ξ (0,N)) → LastEnd x v (ξ (0,N)) → w = v := by
  have hA := (le_add_of_nonneg_right (mul_nonneg hH
    (mul_pos maxSpeed_pos (spatialWidth_pos ht)).le)).trans hx
  have hA' := (le_add_of_nonneg_left (abs_nonneg _)).trans hx
  filter_upwards [free_replacement (E := E) ht hN x hA hA',
    lastEnd_suffix t.coe_nonneg (NNReal.coe_le_coe.mpr hN),contact_terminal t N]
    with ξ hr hs hc hm hw h₀ h₁ w v h₂ h₃
  obtain ⟨y,k,l,hy,hk,hl,he⟩ := FreeCut.shift ht h₁ h₃.1
  have hv := hs x y v h₃ ⟨k,l,hk,hl,he⟩
  have hy' := hy.trans hx
  obtain ⟨hr',h₄⟩ := hw 0 y (by simpa using (abs_nonneg _).trans hA) hy'
  obtain ⟨k',hk'⟩ := WithBot.ne_bot_iff_exists.mp hr'
  have h₅ := (hw x y hA hy').2
  rw [Q0,score0_eq hk'.symm] at h₄
  rw [Q0,score0_eq hk] at h₅
  have h₆ : l = seed y (ξ (t,N)) := WithBot.coe_eq_coe.mp (hl.symm.trans hv.1)
  have h₇ : (seed x (ξ (0,N)) : ℝ) ≤ k+(l:ℝ) := by exact_mod_cast he
  apply hc _ _ _ h₂ hv (hm _ _ _ h₂ hv _ hk'.symm ?_)
  rw [← h₆]
  linarith only [h₇,hE,hr h₀ hw,abs_le.mp h₄,abs_le.mp h₅]

theorem common_end_bound (ht : 0 < t) (hN : t ≤ N) (hH : 0 ≤ H)
    (hR : (R:ℝ) + H*(maxSpeed*spatialWidth t) ≤ A) (hE : 4*E ≤ B) :
    (clocks N).real {ω | ¬CommonEnd R ω} ≤
      process.real {ξ | ¬NearMeeting t N B ξ} +
      (clocks t).real {ω | ¬Window t A E ω} +
      3 * process.real {ξ | ¬FreeCut t N H ξ} := by
  have hl := (spaceMap_law (Equiv.addRight (-R))).measureReal_preimage
    (freeCut_measurable t N H).compl.nullMeasurableSet
  have hr := (spaceMap_law (Equiv.addRight R)).measureReal_preimage
    (freeCut_measurable t N H).compl.nullMeasurableSet
  have hw := (cut_law (sub_zero (t:ℝ))).measureReal_preimage
    (window_measurable t A E).compl.nullMeasurableSet
  change (clocks N).real {ω | CommonEnd R ω}ᶜ ≤ _
  rw [← (cut_law (sub_zero (N:ℝ))).measureReal_preimage
    (commonEnd_measurable R).compl.nullMeasurableSet]
  rw [show 3 * process.real {ξ | ¬FreeCut t N H ξ} =
    process.real {ξ | ¬FreeCut t N H ξ} + (process.real {ξ | ¬FreeCut t N H ξ} +
      process.real {ξ | ¬FreeCut t N H ξ}) by ring]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hw.le))
    ((measureReal_union_le _ _).trans (add_le_add le_rfl
      ((measureReal_union_le _ _).trans (add_le_add hl.le hr.le))))))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [replace_prefix (x := -R) ht hN hH (by simpa using hR) hE,
    replace_prefix (x := R) ht hN hH (by simpa using hR) hE,cut_depth 0 N,cut_consistent 0 N]
    with ξ h₁ h₂ hd hc h
  by_contra hn
  have hm : NearMeeting t N B ξ := by_contra fun e => hn (.inl (.inl e))
  have hw' : Window t A E (ξ (0,t)) := by_contra fun e => hn (.inl (.inr e))
  have h₀ : FreeCut t N H ξ := by_contra fun e => hn (.inr (.inl e))
  obtain ⟨w,h₃⟩ := lastEnd_exists (hd 0)
  obtain ⟨v,h₄⟩ := lastEnd_exists (hd (-R))
  obtain ⟨z,h₅⟩ := lastEnd_exists (hd R)
  have h₆ := h₁ hm hw' h₀ (by_contra fun e => hn (.inr (.inr (.inl e)))) w v h₃ h₄
  have h₇ := h₂ hm hw' h₀ (by_contra fun e => hn (.inr (.inr (.inr e)))) w z h₃ h₅
  exact h (commonEnd_of_extremes hc hd (h₆.symm ▸ h₄) (h₇.symm ▸ h₅))

end Response

end
end KPZ
