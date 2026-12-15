module

public import KPZ.EnvelopeMarks.Weights

@[expose] public section

namespace KPZ.EnvelopeMarks

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier Centered
noncomputable section

variable {t s : ℝ≥0} {x y : ℤ} {n : ℕ} {ξ q p δ L u a : ℝ}

variable {C D E v H R M K m r : ℝ} {ω ν : Sample n} {P : Track}

def Tight (n : ℕ) (s t : ℝ≥0) (y : ℤ) (C D E v H ξ : ℝ) (ω : Sample n) :=
  Good n s t y C D E v H ω ∧ ∀ i : Fin n, StrongPair s D E ξ (ω i)

theorem strong_le (hξ' : ξ ≤ 1/2) (t : ℝ≥0) (x : ℤ) :
    strongCost t ξ x ≤ unitCost t x := by
  have hl := level_one t x
  have hb := beta_pos t
  rw [strong_eq]
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hl hξ') hb.le).trans ?_
  apply le_of_sq_le_sq _ (unit_pos _ _).le
  rw [mul_pow,← sqrt_eq_rpow,sq_sqrt (zero_le_one.trans hl),unit_sq,← level_mul]
  exact le_of_eq (by ring)

theorem tight_change (h : Layout n s t y C D v H R) (g : Tight n s t y C D E v H ξ ω)
    (p : Optimal n s t y ω P) (i : Fin n) (g' : Tight n s t y C D E v H ξ ν)
    (he : ∀ j, j ≠ i → ν j = ω j) :
    Q0 t 0 y (slab 0 n ν) - Q0 t 0 y (slab 0 n ω) ≤ 2*E*strongCost s ξ (jump P i) := by
  obtain ⟨A,hp⟩ := p.trip
  have hl := g.1.location h p i i.isLt.le
  have hr := g.1.location h p (i.val+1) i.isLt
  have hu := g.1.short h p i
  have h₀ := g.2 i _ _ hl hr hu
  have h₁ := g'.2 i _ _ hl hr hu
  have h₂ := resampled_track g'.1.coherent (g'.1.depths n le_rfl) hp p.start p.finish h.partition
    i he h₁.1
  have h₃ := (adjusted_step hp s i (g.1.finite i _)).2
  unfold jump
  linarith only [p.value,h₂,h₃,(abs_le.mp h₀.2).1,(abs_le.mp h₁.2).2]

theorem tight_budget (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1/2) (h : Layout n s t y C D v H R)
    (hR : 0 < R) (hM : (2*E)^2 * (2*allowance n s R ξ) ≤ M^2)
    {G : Set (Sample n)} (hG : ∀ ω ∈ G, Tight n s t y C D E v H ξ ω) :
    Budget (fun ω => Q0 t 0 y (slab 0 n ω)) G M := by
  intro ω hω
  have g := hG ω hω
  obtain ⟨P,hp⟩ := g.1.optimal h
  refine ⟨fun i => 2*E*strongCost s ξ (jump P i),?_,
    fun i ν hν => tight_change h g hp i (hG ν hν)⟩
  have hh := sum_weights hξ hξ' h.size (fun i => jump P i) hR (g.1.sum h hp)
  simp only [mul_pow (2*E),← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans hM

theorem tight_probability (hξ' : ξ ≤ 1/2) (h : Layout n s t y C D v H R)
    (hl : LowerBound s C v) (hr : 1 ≤ r) (hv : v ≤ reachRate (1/2)*t)
    (hu : (clocks t).real {ζ | H < |Q0 t 0 y ζ|} ≤ 5*exp (-v))
    (hp : (clocks s).real {ζ | ¬ StrongPair s D E ξ ζ} ≤ K*D^r*exp (-v))
    (hE : 0 ≤ E) :
    Failure s (Tight n s t y C D E v H ξ) (n*(37+2*K)*D^r*exp (-v)) := by
  have hh : (clocks s).real {ζ | ¬ EveryPair s D E ζ} ≤ K*D^r*exp (-v) := by
    apply le_trans _ hp
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hw hh
    apply hw
    intro i j hi hj he
    obtain ⟨h₀,h₁⟩ := hh i j hi hj he
    exact ⟨h₀,h₁.trans (mul_le_mul_of_nonneg_left (strong_le hξ' _ _) hE)⟩
  have hk (i : Fin n) : Failure s (fun ω : Sample n => StrongPair s D E ξ (ω i))
      (K*D^r*exp (-v)) :=
    ((grid_eval s i).measureReal_preimage
      (measurable_everyPair _ _ _ _).compl.nullMeasurableSet).le.trans hp
  exact ((h.good hl hr hv hu hh).and (Failure.all hk)).trans_eq (by ring)

theorem resample (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1/2) (h : Layout n s t y C D v H R) (hl : LowerBound s C v)
    (hr : 1 ≤ r) (hv : v ≤ reachRate (1/2)*t)
    (hu : (clocks t).real {ξ | H < |Q0 t 0 y ξ|} ≤ 5*exp (-v))
    (hp : (clocks s).real {ω | ¬ StrongPair s D E ξ ω} ≤ K*D^r*exp (-v))
    (hR : 0 < R) (hE : 0 ≤ E) (hM : 0 < M) (hb : (2*E)^2 * (2*allowance n s R ξ) ≤ M^2)
    (hm : 1 ≤ m) (hm' : 3*exp (-m) ≤ 1/2)
    (he : 32*n*(n*(37+2*K)*D^r*exp (-v)) ≤ exp (-m))
    (hf : MemLp (Q0 t 0 y) 2 (clocks t))
    (hw : 3*exp (-m)*(∫ ξ, Q0 t 0 y ξ ^ 2 ∂clocks t) ≤ M^2) :
    (clocks t).real {ξ | 80*m*M < |Q0 t 0 y ξ-B t y|} ≤ 3*exp (-m) := by
  let μ := grid s n
  let bad := {ω | ¬ Tight n s t y C D E v H ξ ω}
  let G := (toMeasurable μ bad)ᶜ
  have hG : MeasurableSet G := (measurableSet_toMeasurable μ bad).compl
  have hg : ∀ ω ∈ G, Tight n s t y C D E v H ξ ω := by
    intro ω hω
    exact of_not_not fun h => hω (subset_toMeasurable μ bad h)
  have h₁ : 32*(Fintype.card (Fin n):ℝ)*μ.real Gᶜ ≤ exp (-m) := by
    rw [Fintype.card_fin,show Gᶜ = toMeasurable μ bad from compl_compl _,Measure.real,
      measure_toMeasurable]
    exact (mul_le_mul_of_nonneg_left (tight_probability hξ' h hl hr hv hu hp hE) (by positivity)).trans he
  have h₂ := measurable_Q0 t 0 y
  have h₃ := h.integral (h₂.pow_const 2)
  have hh := (tight_budget hξ hξ' h hR hb hg).exponential (fun _ => clocks s) hG hM
    (h₂.comp h.whole.measurable) (hf.comp_measurePreserving h.whole) hm hm' h₁
    ((congrArg (fun z => 3*exp (-m)*z) h₃).le.trans hw)
  have h₄ : (∫ ω, Q0 t 0 y (slab 0 n ω) ∂grid s n) = B t y := h.integral h₂
  change (grid s n).real {ω | 80*m*M < |Q0 t 0 y (slab 0 n ω)-
    (∫ ν, Q0 t 0 y (slab 0 n ν) ∂grid s n)|} ≤ 3*exp (-m) at hh
  rw [h₄] at hh
  have hs : MeasurableSet {ξ | 80*m*M < |Q0 t 0 y ξ-B t y|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (h₂.sub_const _))
  rw [← h.whole.measureReal_preimage hs.nullMeasurableSet]
  exact hh

end
end KPZ.EnvelopeMarks
