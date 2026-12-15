module

public import KPZ.Encounter.Powers
public import KPZ.Response.AnnulusTheorem

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Intervals Calibration
open Response.Coordinates
open Response.Coordinates.Annulus
open Fields Real

def Common (J : Prizes) (N : ℝ≥0) (B A W p : ℝ) :=
  ∃ F : Set Input, MeasurableSet F ∧ law.real F ≤ p ∧
    ∀ a : ℝ≥0, B ≤ a → (a:ℝ) ≤ N/2 →
      ∀ᵐ y ∂law, y ∉ F → Narrow J a N A W (timeline y)

theorem site_bounds {n N : ℝ≥0} {a ε : ℝ} {J : Prizes}
    (hn : 1 ≤ n) (hN : n ≤ N) (ha : a ≤ 1) (ha' : a ≤ ε) (hε : 0 < ε)
    (hs : ∀ i ∈ J.indices, J.site i ∈ window 0 ⌊(n:ℝ)^a*spatialWidth n⌋₊) :
    (∀ i ∈ J.indices, J.site i ∈ window 0 ⌊(n:ℝ)^2⌋₊) ∧
      Supported J ((N:ℝ)^ε*spatialWidth N) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hw := spatialWidth_pos (zero_lt_one.trans_le hn)
  constructor
  · intro i hi
    have h : (n:ℝ)^a * spatialWidth n ≤ (n:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul ((rpow_le_rpow_of_exponent_le hn' ha).trans_eq (rpow_one _))
        (spatialWidth_le _) hw.le n.coe_nonneg
    exact mem_window.mpr ((mem_window.mp (hs i hi)).trans (Nat.floor_mono h))
  intro i hi
  have h₁ := Ramp.window_iff.mp (hs i hi)
  rw [Int.cast_zero,sub_zero] at h₁
  exact (h₁.trans (Nat.floor_le (by positivity))).trans
    (mul_le_mul ((rpow_le_rpow_of_exponent_le hn' ha').trans
      (rpow_le_rpow n.coe_nonneg (NNReal.coe_le_coe.mpr hN) hε.le))
      (spatialWidth_mono (zero_lt_one.trans_le hn) hN) hw.le (by positivity))

/-- Probability of the common exceptional event used at the random cut
under the weighted law. -/
theorem all_cuts :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ ε θ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ ζ : ℝ, 0 < ζ → ζ < ρ → ∀ b τ : ℝ, 0 < b → 0 < τ →
      ∀ᶠ n : ℝ≥0 in atTop, ∀ a : ℝ, a ≤ ε → ∀ J : Prizes,
        (∀ i ∈ J.indices, J.site i ∈ window 0 ⌊(n:ℝ)^a*spatialWidth n⌋₊) →
        Common J (n^(1+ζ)) ((n:ℝ)^(1-ρ/8)) (8*(log (n:ℝ))^b)
          (τ*spatialWidth (n^(1-ρ/2))) ((n:ℝ)^(-θ)) := by
  obtain ⟨C,δ,σ,ε,hC,hδ,_,hσ,hε,h⟩ := diameter angular_contraction beta_growth
    Centered.tail superlinear_loss (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  obtain ⟨D,p,hD,hp,hG⟩ := global_motion
  let θ := min (min (δ/3) (σ/4)) (1/4)
  have hθ : 0 < θ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hθ' : θ ≤ 1/4 := min_le_right _ _
  have hd : 3*θ ≤ δ := by
    have : θ ≤ δ/3 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hs : 4*θ ≤ σ := by
    have : θ ≤ σ/4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hθ)] with ρ hρ
  change ρ < θ at hρ
  refine ⟨min ε 1,θ,lt_min hε one_pos,min_le_right _ _,hθ,by linarith,?_⟩
  intro ζ hζ hζ' b τ hb hτ
  filter_upwards [eventually_ge_atTop 1,mesh_times hθ' hd hρ hζ hζ',
    mesh_error hC hθ hθ' (hζ'.trans hρ) hs,mesh_slack hθ' hζ hb,
    first_width hC hσ hζ hζ' (by linarith) (half_pos hτ),
    second_width hD hp hθ hθ' hρ (half_pos hτ),
    eventually_large (show (0:ℝ) < 1 by norm_num) h,
    motion_failure hD,Truncation.scale_tendsto.eventually_ge_atTop 1]
    with n hn hm he hA h₁ h₂ hh hf hy a ha J hJ
  let N := n^(1+ζ)
  let M := n^(1-θ)
  have heq : (N:ℝ) = (n:ℝ)^(1+ζ) := NNReal.coe_rpow _ _
  obtain ⟨hnN,hN,hM,hL,hu,hl⟩ := hm
  obtain ⟨hsite,hsup⟩ := site_bounds hn hnN (ha.trans (min_le_right _ _))
    (ha.trans (min_le_left _ _)) hε hJ
  have hc := hh N (by rw [rpow_one]; exact NNReal.coe_le_coe.mpr hnN)
  obtain ⟨hD',hw⟩ := h₂ N hN
  have hg (S : Set ℝ) (hS : S.Countable) (h₀ : 0 ∈ S) (ht : (N:ℝ) ∈ S) :=
    (hG S hS h₀ N (hn.trans hnN) ht _ hy ⌊(n:ℝ)^2⌋₊).trans hf
  have hp' : 0 ≤ C*(N:ℝ)^(-σ) := by positivity
  obtain ⟨F,hF,hp,hf⟩ := uniform hM hu hL hA.2 hD' hp' hsite
    (fun b hb ht => hc b hb ht _ hA.1 J hsup) hg
  refine ⟨F,hF,hp.trans (he N hnN heq),?_⟩
  intro t ht ht'
  filter_upwards [hf t (hl.trans ht) ht'] with y hy hn x z hx hz
  exact (hy hn x z hx hz).trans ((add_le_add (h₁ N hnN heq) hw).trans_eq (by ring))

end
end KPZ.Encounter
