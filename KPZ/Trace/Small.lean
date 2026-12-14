module

public import KPZ.Trace.Event

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Real Set Penalty KPZ.Lattice Filter Topology
noncomputable section

open Savings
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {f : Filter ℕ} {μ : ℕ → Measure Ω}
  [∀ n, IsProbabilityMeasure (μ n)] {Z : ℕ → Point → Ω → ℝ}
  {W : ℕ → ℝ} {w : ℕ → ℕ → Ω → List Point} {D b R : ℕ} {G C M : ℝ}

theorem Covered.small (hc : Covered f μ Z w W) (ht : InTube f μ w D b G W)
    (hw : ∀ᶠ n in f, 0 < W n) (hM : 0 ≤ M)
    (hz : ∀ᶠ n in f, Regular (μ n) (Z n) R C M) : SmallTail f μ Z w := by
  intro d hd η hη
  let s := share d η
  have hs : 0 < s := by unfold s share; positivity
  have hs₄ : 0 < s/4 := by positivity
  have hη' : 0 < η/4 := by positivity
  obtain ⟨U,hU,h₁⟩ := large_ratio ((b:ℝ)*G*(2*M)) (half_pos hs)
  have hu := zero_lt_one.trans_le hU
  obtain ⟨F,hF,hf⟩ := large_ratio (3*leading R b C) hs₄
  obtain ⟨K,hK,hk⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_const_div_atTop_nhds_zero_nat (2*factor R b)).eventually_le_const hs₄)).exists
  obtain ⟨H,τ,δ,A₀,hτ,hδ,hg⟩ := hc K hK F hF U hu (η/4) hη'
  let P := lowerOrder R b ⌊F⌋₊ τ H C M
  obtain ⟨A,hA₀,hA,ha,h₂⟩ := ((eventually_ge_atTop A₀).and ((eventually_ge_atTop 1).and
    (((tendsto_const_div_atTop_nhds_zero_nat (2*P*(D+1:ℝ))).eventually_le_const hs₄).and
    (rare_rate hδ hs D b R)))).exists
  filter_upwards [eventually_ge_atTop (A:ℝ)] with x hx
  filter_upwards [hg,hz,hw,ht (η/4) hη'] with n hn hn' hw' ht'
  obtain ⟨r,hr⟩ := exists_cutoff (μ n) (Z n) A (U*W n) δ
  have hb : ∀ᶠ N : ℕ in atTop, (μ n).real (bandEvent (Z n) (w n N) D b A r N d) ≤ η/2 := by
    rcases hr.selected with hr₀|⟨hr₀,hr₁,hp⟩
    · subst r
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [band_zero_prob _ _ _ _ _ _ hd hN]
      exact (half_pos hη).le
    have hr' := hA.trans hr₀
    filter_upwards [hn r hr' (hA₀.trans hr₀) hr₁ hp,
      hn'.sign_prob hA hr' hF hK hτ hd hη hf hk ha] with N hc he
    obtain ⟨k,g,hk',hg',hc'⟩ := hc
    exact band_prob (he k g hk' hg') hc'
  filter_upwards [hb,ht',eventually_ge_atTop 1] with N hN htN hnN
  obtain ⟨S,hS,hv⟩ := htN
  exact trace_prob hv (hn'.error_prob hr hA hδ hM rfl hu hw' h₁ (h₂ N hnN)
    hS hnN hd) hN (mul_pos hu hw') hx

end
end KPZ.Trace
