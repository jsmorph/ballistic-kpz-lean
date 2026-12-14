module

public import KPZ.Panels.LongDet

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice Hull

variable {J P : ℕ} {U : Ultrafilter ℕ} {C : ℕ → Setup}
  {κ K₀ h K ε : ℝ}

theorem support_abs (hs : Supports (U:Filter ℕ) C P h K) :
    Supports (U:Filter ℕ) C P |h| K := by
  rcases le_total 0 h with hh|hh
  · rwa [abs_of_nonneg hh]
  rw [abs_of_nonpos hh]
  exact hs.reflect

theorem long_price_uniform (hs : Spacing J P) (hκ : 0 < κ)
    (h₀ : Supports (U:Filter ℕ) C P κ K₀) (hK : Supports (U:Filter ℕ) C P h K)
    (B : ℕ → ℕ) (L : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ A : ℝ in atTop, ∀ᶠ n in (U:Filter ℕ),
      OnEvents (inputs (C n).Λ) (fun N ω => ∀ X, Eligible (C n) (B n) L N ω X →
        highSavings (C n) P A ω (cells (C n) X N (4*J)) ≤ δ*N →
        h*displacement (C n) X N - K*N ≤ payment (C n) X N ω + ε*N) := by
  obtain ⟨D,hD,hl⟩ := regulation hs hκ h₀ B L
  let r := tourFactor (4*J)*D
  let δ := ε/(4*(r+20))
  have hr : 0 < r := Nat.mul_pos (tourFactor_pos _) hD
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ*(4*(r+20)) = ε := div_mul_cancel₀ _ (by positivity)
  have hK' := support_abs hK
  refine ⟨δ,hd,?_⟩
  filter_upwards [field_bound hs hK' (abs_nonneg h) hd] with A ha
  obtain ⟨f,hf,hg⟩ := ha
  obtain ⟨T,ht,hT⟩ := ((budget_transfer hs hK' hf hd D).and (eventually_gt_atTop (2*J))).exists
  filter_upwards [hl,hg,ht] with n hn hn' hn''
  apply ((hn.and hn').and hn'').eventual_mono
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (B n),long_det (C n) hs hT h K hd]
    with N hN hb hdet
  intro ω hω X hx hy
  have hv := (hω.1.1 X hx).1
  have hx' := hx.2.1.trans hb
  have htour : Tour 0 (r*N) (cells (C n) X N (4*J)) := by
    apply (path_tour hx' hN (4*J)).mono
    rw [show r*N = tourFactor (4*J)*(D*N) by unfold r; rw [mul_assoc]]
    exact Nat.mul_le_mul_left _ hv
  have hz := hω.1.2 _ (Nat.le_mul_of_pos_left _ hr) X N hx.1 htour
  have hm := hω.2 X hx.1 hx' hv _ hz
  have hprice := hdet ω X _ hx.1 hm
  rw [Nat.cast_mul] at hprice
  have hu : (1:ℝ) ≤ N := by exact_mod_cast hN
  linarith only [hprice,hy,congrArg (fun x : ℝ => x*N) he,
    mul_le_mul_of_nonneg_left hu hd.le,
    mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) N),
    mul_nonneg (mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) r))
      (Nat.cast_nonneg (α := ℝ) N)]

end
end KPZ.Panels
