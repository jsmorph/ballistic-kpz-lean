module

public import KPZ.Turns.Lengths

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

theorem Flat.no_flat (F : Flat α) : False := by
  obtain ⟨J,p,hp,hh⟩ := F.return_saving
  obtain ⟨C,hC,he⟩ := F.mean_and_square
  obtain ⟨K,hK,hs⟩ := F.strip (show 0 < (2:ℕ)^J by positivity)
  let ε := p/32
  have hε : 0 < ε := by unfold ε; positivity
  let L := C*2^J
  have hL : 0 < L := by unfold L; positivity
  let M := (L^2+2*K)/ε
  have hM : 0 < M := by unfold M; positivity
  have h₀ : L^2+2*K ≤ ε*M := (mul_div_cancel₀ _ hε.ne').symm.le
  obtain ⟨ζ,hζ,hζ',hg⟩ := prescribed_gap F.toSetup hε hM J
  have hb := hs (1/4) ζ M ε (by norm_num) hζ hζ' hM hε
  have := F.ne
  have hf : ∀ᶠ i : ℕ in F.l, p ≤ 16*ε := by
    filter_upwards [F.touch,F.eventually hh,F.eventually ((tendsto_add_atTop_nat J).eventually he),
      F.eventually hg,hb] with i ht hh he hg hb
    obtain ⟨n,h,hn,hn',htotal,h₁,h₂,h₃⟩ := hg
    obtain ⟨R,hw,hR⟩ := hb n hn hn'
    change R.Bound n (amplitude α i) M ε K at hR
    have ha := amplitude_pos α i
    have hnear : Near α i := by
      unfold Near
      rw [show amplitude α i = beta (2^i) from ht]
      exact le_mul_of_one_le_left (beta_pos _).le (by norm_num)
    have h₄ : (∫ ξ, positive (total n h) ξ ^ 2 ∂clocks (total n h)) ≤ (L*amplitude α i)^2 := by
      rw [htotal,coe_duration]
      apply he.2.trans
      apply pow_le_pow_left₀ (mul_pos hC (amplitude_pos _ _)).le
      unfold L
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (F.growth_bound i J) hC.le
    have hv := hR.vertical_bound ha hM hε h₁ h₂ (h₃ _ hw) h₄ h₀
    apply le_trans _ hv
    apply terminalPos_mean ha
    rw [htotal]
    exact hh hnear
  have h : p ≤ 16*ε := hf.exists.choose_spec
  unfold ε at h
  linarith only [hp,h]

theorem turns (hl : 0 < loss (1/4)) (hα : 0 < α) (hα' : α ≤ 1/2) : Contact.Turns α := by
  obtain ⟨A⟩ := setup hl hα hα'
  by_contra h
  obtain ⟨F⟩ := flat_of_failure A h
  exact F.no_flat

end
end KPZ.Turns
