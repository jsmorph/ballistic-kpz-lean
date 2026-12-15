module

public import KPZ.Horizon.Envelope
public import KPZ.Horizon.Supremum

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference
open Profiles hiding position
open KPZDirectedLandscape Intrinsic Drift Set

variable {w : Seeds} {N : ℕ → ℕ} {i : ℕ → ℤ} {a b x : ℝ}

theorem bonus_limit (hab : a < b) (h₁ : Good w.1) (h₂ : Good w.2)
    (hN : Tendsto N atTop atTop) (hi : Tendsto (fun j => position (N j) (i j)) atTop (𝓝 x)) :
    Tendsto (fun j => bonus a b w (N j) (i j)) atTop
      (𝓝 (running (gap a b w.1.2 w.2.2) x)) := by
  let δ := (b-a)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hab)
  obtain ⟨B,hB⟩ := envelopes h₁ h₂ a b hδ
  refine moving_supremum (S := fun j => Iic (i j)) (T := Iic x)
    (f := fun j => advantage a b w (N j)) (X := fun j => position (N j))
    (g := gap a b w.1.2 w.2.2) ?_ (fun _ => running_le_iff
      (gap_finite hab h₁.small h₂.small x)) ?_ ?_ ?_
  · filter_upwards [hN.eventually hB,hN.eventually (eventually_gt_atTop 0)] with j hj hn r
    exact bonus_le_iff hn (hj.bound hδ.le (by unfold δ; linarith) _).1
  · intro z hz
    refine ⟨fun j => min (site z (N j)) (i j),Eventually.of_forall (fun _ => mem_Iic.mpr (min_le_right _ _)),?_⟩
    have h := ((site_limit z).comp hN).min hi
    rw [min_eq_left (mem_Iic.mp hz)] at h
    simp only [(position_mono _).map_min]
    exact h
  · intro r
    refine ⟨max (x+1) ((B-r)/δ),?_⟩
    filter_upwards [hN.eventually hB,hi.eventually_lt_const (lt_add_one x)]
      with j hj hj' z hz hr
    rcases le_total 0 (position (N j) z) with he|he
    · rw [abs_of_nonneg he]
      exact le_max_of_le_left ((position_mono _ hz).trans hj'.le)
    rw [abs_of_nonpos he]
    refine le_max_of_le_right ((le_div_iff₀ hδ).mpr ?_)
    have h := hr.trans_le (hj z)
    rw [abs_of_nonpos he] at h
    unfold δ at h ⊢
    linarith only [h]
  intro k j r hk hj hr
  exact ⟨le_of_tendsto_of_tendsto hr (hi.comp hk)
    (hj.mono fun _ hz => position_mono _ hz),advantage_limit h₁ h₂ _ _ (hN.comp hk) hr⟩

theorem level_limit (hab : a < b) (h₁ : Good w.1) (h₂ : Good w.2)
    (hN : Tendsto N atTop atTop) (hi : Tendsto (fun j => position (N j) (i j)) atTop (𝓝 x)) :
    Tendsto (fun j => level a b w (N j) (i j)) atTop
      (𝓝 (upper a b w.1.2 w.2.2 x)) := by
  apply ((h₁.input_limit a hN hi).add (bonus_limit hab h₁ h₂ hN hi)).congr
  intro j
  simp [bonus]

def pinnedLevel (a b : ℝ) (w : Seeds) (n : ℕ) : Row := fun i =>
  Response.walk i (increments (sampleRows a b n w)).2 / (2*n)

theorem pinnedLevel_eq (a b : ℝ) (w : Seeds) (n : ℕ) (i : ℤ) :
    pinnedLevel a b w n i = level a b w n i - level a b w n 0 := by
  have h := congrFun (profile_gradient (higher (sampleRows a b n w))) i
  unfold Reference.profile at h
  unfold pinnedLevel increments level
  rw [eq_sub_of_add_eq h,sub_div]

theorem pinned_limit (hab : a < b) (h₁ : Good w.1) (h₂ : Good w.2)
    (hN : Tendsto N atTop atTop) (hi : Tendsto (fun j => position (N j) (i j)) atTop (𝓝 x)) :
    Tendsto (fun j => pinnedLevel a b w (N j) (i j)) atTop
      (𝓝 ((pair a b (lines w)).2 x)) := by
  simp only [pinnedLevel_eq,pair_second,lines]
  exact (level_limit hab h₁ h₂ hN hi).sub
    (level_limit hab h₁ h₂ hN (i := fun _ => 0) (by simp [position]))

end
end KPZ.Horizon
