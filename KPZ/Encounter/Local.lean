module

public import KPZ.Encounter.Comparison
public import KPZ.Encounter.Theorem
public import KPZ.Response.MeetingInput

@[expose] public section

namespace KPZ.Encounter

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Geometry
open Response.Coordinates.Shell

open Matching.Bounds

/-- Combine the interior cut, meeting, shell, and row estimates for the
two-system exchange.  The shell confidence and the constant D₀ precede
the meeting thresholds.  The window depth is chosen last. -/
theorem local_exchange (h : MeetingInput) : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1/2 ∧ LocalExchange ζ := by
  obtain ⟨ρ,hb,hρ,hρ'⟩ := (bulk.and ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from
    eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))))).exists
  change ρ < 1 at hρ'
  let ζ := ρ/2
  have hz : 0 < ζ := half_pos hρ
  have hz' : ζ < 1/2 := by unfold ζ; linarith
  have hl : 0 < ρ/8 := by positivity
  let k := 5000/(ρ/8)
  have hk : 0 < k := by unfold k; positivity
  have hkr : k*(ρ/8) = 5000 := div_mul_cancel₀ _ hl.ne'
  obtain ⟨μ,G,_,hg⟩ := Shell.geometry hk
  obtain ⟨ξ,hx,hx',hm⟩ := h hρ hρ' hl (D_one μ)
  obtain ⟨w₀,hw,_,hs⟩ := small μ hx hx'
  obtain ⟨ξ',hx₁,hx₂,d,H,hd,_,hH,hm⟩ := hm w₀ hw
  obtain ⟨A⟩ := hs ξ' hx₁ hx₂
  obtain ⟨u,hu,hu'⟩ := ((ratio_small A).and (eventually_ge_atTop 1)).exists
  obtain ⟨U⟩ := Matching.Bounds.uniform A k hu
  obtain ⟨l₀,hg⟩ := hg (K μ) (ratio_pos u)
  let S := Set.range (fun q : ℚ => (q:ℝ))
  have hS : S.Countable := Set.countable_range _
  have hrat : ∀ q : ℚ, (q:ℝ) ∈ S := fun q => ⟨q,rfl⟩
  refine ⟨ζ,hz,hz',?_⟩
  filter_upwards [hb ζ hz (half_lt_self hρ) hz'] with b hb
  obtain ⟨a,d',H',ha,ha',hd',hd₁,hH',hb⟩ := hb
  let p : Parameters := ⟨a,ha,ha',min d' d,lt_min hd' hd,(min_le_left _ _).trans hd₁,
    1+H'+H,by positivity,U.C,U.large,U.p/2,half_pos U.positive,u,ρ/8,hl,20,k,hk,
    by linarith only [hkr],by linarith only [hkr,hρ']⟩
  refine ⟨p,?_⟩
  filter_upwards [eventually_ge_atTop 1,Late.horizon hz hz',polylog hρ' (ratio_pos u) b,
    schedule hρ hρ' (D_one μ) hu' G w₀ (max U.threshold l₀),
    Annulus.mass_bound p.d_pos,hb (ratio u) (ratio_pos u),hm b]
    with n hn hN hs hsched hmass hb hm e f he hf
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let N := n^(1+ζ)
  have hN' : N ≤ n^2 := by exact_mod_cast hN.2.2
  obtain ⟨D₁,M,g,hr⟩ := hsched N hN'
  obtain ⟨E,hE,ht,hext⟩ := hg g N (fun i => (le_max_right _ _).trans (hr.start i))
    (hr.large hn' hN.1 hρ) hr.cover S hS hrat
  have hv (e : Experiment)
      (he : e.Admissible ⌊(n:ℝ)^p.a*spatialWidth n⌋₊ ((n:ℝ)^(-p.a)*spatialWidth n)) :
      Nonempty (One p e n N g S ρ ((log (n:ℝ))^b) (D μ) ξ ξ' w₀) := by
    have hw₁ := spatialWidth_pos (zero_lt_one.trans_le hn)
    have hn₁ := zero_lt_one.trans_le hn'
    have hgap : 0 < (n:ℝ)^(-p.a)*spatialWidth n := by positivity
    have hwide := he.widen hn' p.a_le
    obtain ⟨F,hF,h₁,h₂⟩ := hb a ha le_rfl e he
    obtain ⟨V,hV,h₃,h₄⟩ := hm N hN.1 hN' e _ hwide hgap g hr.many hr.low hr.high S hS hrat
    exact one hn' (show 1 ≤ 1+H'+H by linarith only [hH,hH'])
      (show H'+H ≤ 1+H'+H by linarith) hH' hH (min_le_left _ _) (min_le_right _ _)
      (hmass N hN.1 hN.2.2 e _ hgap hwide) hF hV h₁ h₃ h₂ h₄
  obtain ⟨v⟩ := hv e he
  obtain ⟨v'⟩ := hv f hf
  refine comparison (p := p) U rfl rfl rfl rfl hρ hn' hN.1
    ⟨hr.many,hr.few,hr.depth,fun i => (le_max_left _ _).trans (hr.start i),
      hr.width,hr.gate,hr.low,hr.high,hr.room,hr.cover⟩
    hs.1 (fun i => hs.2 _ (hr.low i)) hS hrat hE ht hext v v'

end
end KPZ.Encounter
