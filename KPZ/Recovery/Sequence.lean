module

public import KPZ.Recovery.Pair

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Penalty Road Local Junction Tests Realize
open scoped Classical
noncomputable section

variable {c : Setup} {M n T j P Λ : ℕ} {s u w ξ δ z D : ℝ}

open Hull Topology Separation
variable {d : Setup} {B : ComparisonBounds} {p : PeriodPair} {ε : ℝ}

variable {a : ℕ → PeriodPair} {C E : ℕ → Setup} {F : Filter ℕ}

theorem select (hs : Parameters s M) (hp : ∀ k, Comparable s M 2 B (a k))
    (hn : Tendsto (fun k => (a k).n * (a k).w) atTop atTop)
    (hw : Tendsto (fun k => ((a k).n' * (a k).w') / ((a k).n * (a k).w)) atTop atTop) :
    ∃ C E : ℕ → Setup, ∀ᶠ k in atTop, Frames s B (a k) (C k) (E k) := by
  have hx : ∀ᶠ k in atTop, ∃ c d, Frames s B (a k) c d := by
    filter_upwards [hn.eventually (eventually_ge_atTop (1000/s)),
      hw.eventually (eventually_ge_atTop 1)] with k he hl
    have ht := mul_pos (Nat.cast_pos.mpr (hp k).early.length) (hp k).early.positive
    exact frames hs (hp k) he (he.trans ((one_le_div ht).mp hl))
  obtain ⟨_,c,d,_⟩ := hx.exists
  have ha (k : ℕ) : ∃ x y, (∃ v w, Frames s B (a k) v w) → Frames s B (a k) x y := by
    by_cases h : ∃ v w, Frames s B (a k) v w
    · obtain ⟨x,y,hxy⟩ := h
      exact ⟨x,y,fun _ => hxy⟩
    exact ⟨c,d,fun t => (h t).elim⟩
  choose C E h using ha
  exact ⟨C,E,hx.mono h⟩

theorem later_periods (hs : Parameters s M) (hp : ∀ k, Comparable s M 2 B (a k))
    (hf : ∀ᶠ k in F, Frames s B (a k) (C k) (E k))
    (hl : Tendsto (fun k => ((a k).n':ℝ) / (a k).n) F atTop)
    (hw : Tendsto (fun k => ((a k).n' * (a k).w') / ((a k).n * (a k).w)) F atTop) :
    Later.Periods F C E := by
  refine ⟨⟨B.C+1,?_⟩,?_⟩
  · filter_upwards [hf,hw.eventually (eventually_ge_atTop 1)] with k hk hh
    exact hk.compatible hs (hp k) hh
  apply hl.inv_tendsto_atTop.congr'
  filter_upwards [hf] with k hk
  exact (hk.ratios hs (hp k)).2.symm

theorem target_limit (U : Ultrafilter ℕ) (hp : ∀ k, Comparable s M 2 B (a k)) :
    ∃ u ∈ Icc B.lo B.hi, Tendsto (fun k => speedRatio (a k)) (U:Filter ℕ) (𝓝 u) := by
  have h : ↑(U.map (fun k => speedRatio (a k))) ≤ 𝓟 (Icc B.lo B.hi) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact Eventually.of_forall fun k => target_bounds (hp k)
  obtain ⟨x,hx,ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
  rw [Ultrafilter.coe_map] at ht
  exact ⟨x,hx,ht⟩

theorem attainable_target {U : Ultrafilter ℕ} {J : ℕ} {ν : ℝ}
    (hs : Parameters s M) (hp : ∀ k, Comparable s M 2 B (a k))
    (hf : ∀ᶠ k in (U:Filter ℕ), Frames s B (a k) (C k) (E k))
    (hl : Later.Periods (U:Filter ℕ) C E)
    (hv : Tendsto (fun k => speedRatio (a k)) (U:Filter ℕ) (𝓝 u))
    (hr : Spacing J P) (hg : 100002 ≤ (1-ν)*J) (hu : |u| < ν) :
    (u,B.D) ∈ attainable (U:Filter ℕ) C P := by
  have ht := threshold_pos hs B
  have hb := positive_support (P := P) ht B.positive.le
    (hf.mono fun k hk => (hk.controls hs (hp k)).1)
  exact periods_price hl hr (div_pos B.positive ht) hb
    (hf.mono fun k hk => (hk.controls hs (hp k)).2) hv
    ⟨_,road_nonneg _ _ hr hg ((abs_nonneg _).trans hu.le) le_rfl,hu⟩

theorem recover (hs : Parameters s M) (hp : Comparable s M 2 B p)
    (hf : Frames s B p c d) (r : Rounded P T j s u z ξ)
    (ho : Offer c P T j (strip c u 0 (ξ*T)) (B.D+3*ξ)) (hε : 0 < ε)
    (hx : ξ ≤ ε/3) (hz : |u-z| ≤ ε*B.lo/2) (hv : |speedRatio p-u| ≤ ε*B.lo/2) :
    Recovered s M B.D ε p T := by
  obtain ⟨ha,hb⟩ := r.price hs hp.early hf.early ho
  rw [hf.earlyΛ,hf.earlyβ] at hb
  refine ⟨z*p.w,ha,?_,hb.trans ?_⟩
  · have h := (target_bounds hp).1
    have hl := B.lower.trans_le h
    have hw := hp.early.positive
    have he : z*p.w/p.target = z/speedRatio p := by
      rw [speedRatio,div_div_eq_mul_div]
    rw [he,div_sub_one hl.ne',abs_div,abs_of_pos hl,div_le_iff₀ hl,abs_sub_comm]
    apply (abs_sub_le _ u _).trans
    linarith only [hv,hz,mul_le_mul_of_nonneg_left h hε.le]
  have := hs.positive
  have := hp.positive
  calc
    _ = (1+s)*T*p.β*(B.D+3*ξ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hx]) (by positivity)

/-- Proposition 8.4.  One integer multiplier works along an unbounded subsequence. -/
theorem two_periods (hs : Parameters s M) : TwoPeriods s M 2 := by
  intro B a hp hn hl hw ε hε
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨C,E,hf⟩ := select hs hp hn hw
  have hf' := hf.filter_mono hU
  have hh := later_periods hs hp hf' (hl.mono_left hU) (hw.mono_left hU)
  obtain ⟨u,⟨hu,hu'⟩,hv⟩ := target_limit U hp
  have hu₀ := B.lower.trans_le hu
  obtain ⟨ν,hν,hν'⟩ := exists_between (hu'.trans_lt B.upper)
  have huν : |u| < ν := by rwa [abs_of_pos hu₀]
  obtain ⟨J,hJ,hg⟩ := ((eventually_ge_atTop 400000).and
    (eventual_small 100002 (sub_pos.mpr hν'))).exists
  let P := 12*J
  have hr : Spacing J P := ⟨hJ,le_rfl⟩
  have ha := attainable_target hs hp hf' hh hv hr hg huν
  let ξ := min (s*u/10000) (ε/3)
  have hx : 0 < ξ := by have := hs.positive; unfold ξ; positivity
  obtain ⟨δ,hδ,ho⟩ := offer hr hν'.le hg huν hx ha
  have hδ' : 0 < ε*B.lo/2 := by have := B.lower; positivity
  obtain ⟨T,ht,j,z,r,hj,hz⟩ := (ho.and
    (round_width P hs.positive hu₀ (hν.trans hν').le hx (min_le_left _ _)
      (lt_min hδ hδ'))).exists
  refine ⟨T,by have := r.large; omega,?_⟩
  have hn' := hv.eventually (Metric.ball_mem_nhds u hδ')
  have hs' : ∀ᶠ k in (U:Filter ℕ), Recovered s M B.D ε (a k) T := by
    filter_upwards [hf',ht,hn'] with k hk hk' hk''
    rw [Real.dist_eq] at hk''
    apply recover hs (hp k) hk r _ hε (min_le_right _ _) (hz.trans (min_le_right _ _)) hk''.le
    apply hk'
    rw [Int.cast_natCast]
    exact hj.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  exact hs'.frequently.filter_mono hU

end
end KPZ.Recovery
