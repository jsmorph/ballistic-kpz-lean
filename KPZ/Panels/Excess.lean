module

public import KPZ.Panels.GapSum

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull

variable {J P : ℕ} {U : Ultrafilter ℕ} {C : ℕ → Setup} {M ε : ℝ}

theorem excess_events (hs : Spacing J P)
    (hm : 0 ≤ M) (hu : ∀ x ∈ attainable (U:Filter ℕ) C P, |x.1| ≤ M)
    (B : ℕ → ℕ) (L : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ),
      OnEvents (inputs (C n).Λ) (fun N ω => ∀ X, Eligible (C n) (B n) L N ω X →
        totalExcess (C n) X M N T ≤ ε*N) := by
  have hsupp (κ : ℝ) (hk : 0 ≤ κ) : Supports (U:Filter ℕ) C P κ (κ*M) := by
    intro x hx
    exact (sub_le_self _ (Hull.nonneg hx)).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hu _ hx)) hk)
  obtain ⟨D,_,hD⟩ := regulation hs zero_lt_one (hsupp 1 zero_le_one) B L
  obtain ⟨G,hg,hG⟩ := ordinary_bound hs (show (0:ℝ) < 1 from zero_lt_one)
  let Q := 3*|L|+1+8*D+3*(G+D+1)
  let κ := Q/(ε/2)
  have hq : 0 < Q := by unfold Q; positivity
  have hk : 0 < κ := by unfold κ; positivity
  have hκ : Q = κ*(ε/2) := (div_mul_cancel₀ _ (half_pos hε).ne').symm
  obtain ⟨f,hf,h⟩ := hG (hsupp κ hk.le) hk.le
  filter_upwards [eventually_gt_atTop (4*J),budget_transfer hs (hsupp κ hk.le) hf zero_lt_one D,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*(1+M)*J/(ε/2)))]
    with T hT ht ht'
  have he : 4*(1+M)*J ≤ ε/2*T := by
    rw [mul_comm (ε/2)]
    exact (div_le_iff₀ (half_pos hε)).mp ht'
  filter_upwards [hD,h,ht] with n hn hn' hn''
  apply ((hn.and hn').and hn'').eventual_mono
  filter_upwards [eventually_ge_atTop (B n),gap_det (C n) hs hm hk.le (half_pos hε) hT he L]
    with N hb hdet
  intro ω hω X hx
  obtain ⟨hv,hd⟩ := hω.1.1 X hx
  have ho := hx.2.1.trans hb
  have hv' : (variation (C n) X N:ℝ) ≤ D*N := by exact_mod_cast hv
  have hz := hω.2 X hx.1 ho hv _ (hω.1.2 X hx.1 ho)
  have hu' := hdet ω X _ _ hx.1 hx.2.2 hd hz
  apply le_of_mul_le_mul_left _ hk
  have hp := congrArg (fun y : ℝ => y*N) hκ
  unfold Q at hp
  linarith only [hv',hu',hp]

theorem excess_bound (hs : Spacing J P)
    (hm : 0 ≤ M) (hu : ∀ x ∈ attainable (U:Filter ℕ) C P, |x.1| ≤ M)
    (B : ℕ → ℕ) (L : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), ∀ η > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ¬ ∀ X, Eligible (C n) (B n) L N ω X →
        totalExcess (C n) X M N T ≤ ε*N} ≤ η := by
  filter_upwards [excess_events hs hm hu B L hε] with T ht
  filter_upwards [ht] with n hn using fun _ hη => hn.measure hη

end
end KPZ.Panels
