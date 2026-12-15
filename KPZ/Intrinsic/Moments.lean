module

public import KPZ.Intrinsic.Field

@[expose] public section

namespace KPZ.Intrinsic

open MeasureTheory Filter Set Topology Interpolation Intervals Fields Calibration
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped ENNReal NNReal
noncomputable section

variable {W A : ℕ → ℝ} {p α C : ℝ} {K : Set R4up} {n : ℕ}

def Near (K : Set R4up) (n : ℕ) (W : ℝ) (i : Vertex) :=
  ∃ z ∈ K, Corners (scale W n z.1) i

structure OnGrid (K : Set R4up) (n : ℕ) (W A p α C : ℝ) : Prop where
  time : 0 < n
  space : 0 < W
  bound : ∀ i, Near K n W i →
    eLpNorm (value A i) (ENNReal.ofReal p) process ≤ ENNReal.ofReal C
  step : ∀ i j, Near K n W i → Near K n W j →
    eLpNorm (value A i - value A j) (ENNReal.ofReal p) process ≤
      ENNReal.ofReal (C * dist (embed W n i) (embed W n j)^α)

def GridMoments (W A : ℕ → ℝ) (p α : ℝ) :=
  ∀ K : Set R4up, IsCompact K → K.Nonempty →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, OnGrid K n (W n) (A n) p α C

theorem moment_of_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (hp : 0 < p)
    (hC : 0 ≤ C) (h : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) :
    (∫⁻ ω, ENNReal.ofReal (|f ω|^p) ∂μ) ≤ ENNReal.ofReal (C^p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le,one_div] at h
  have h' := ENNReal.rpow_le_rpow h hp.le
  rw [ENNReal.rpow_inv_rpow hp.ne',ENNReal.ofReal_rpow_of_nonneg hC hp.le] at h'
  simpa only [Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le] using h'

variable {w a : ℝ}

theorem OnGrid.anchor (h : OnGrid K n w a p α C) (hp : 1 ≤ p)
    (hC : 0 ≤ C) (o : K) :
    (∫⁻ f, ENNReal.ofReal (|f o|^p) ∂(law n w a : Measure Passage)) ≤
      ENNReal.ofReal (C^p) := by
  rw [law_eq,lintegral_map (by
    have hm : Measurable (fun f : Passage => |f o|) :=
      continuous_abs.measurable.comp (ContinuousMap.measurable_eval _)
    exact (hm.pow_const p).ennreal_ofReal) (measurable_field _ _ _)]
  apply moment_of_norm ((ContinuousMap.measurable_eval _).comp (measurable_field _ _ _))
    (zero_lt_one.trans_le hp) hC
  exact rectangle_le (ENNReal.one_le_ofReal.mpr hp)
    (fun i hi => h.bound i ⟨o,o.property,hi⟩)

theorem OnGrid.increment (h : OnGrid K n w a p α C) (hp : 1 ≤ p)
    (hC : 0 ≤ C) (hα : 0 < α) (hα' : α ≤ 1) (x y : K) :
    (∫⁻ f, ENNReal.ofReal (dist (f x) (f y)^p) ∂(law n w a : Measure Passage)) ≤
      ENNReal.ofReal ((81*C)^p*dist (x : R4up) (y : R4up)^(α*p)) := by
  rw [law_eq,lintegral_map (by fun_prop) (measurable_field _ _ _),
    Real.rpow_mul dist_nonneg,← Real.mul_rpow (by positivity) (by positivity)]
  simp only [Real.dist_eq]
  have hm (o : K) : Measurable (fun ω => field n w a ω o) :=
    (ContinuousMap.measurable_eval _).comp (measurable_field _ _ _)
  apply moment_of_norm ((hm x).sub (hm y)) (zero_lt_one.trans_le hp) (by positivity)
  exact Interpolation.increment (z := x.val.val) (z' := y.val.val)
    (ENNReal.one_le_ofReal.mpr hp) h.space (Nat.cast_pos.mpr h.time) hC hα hα'
    (fun i j hi hj => h.step i j ⟨_,x.property,hi⟩ ⟨_,y.property,hj⟩)

theorem GridMoments.local_bounds (h : GridMoments W A p α)
    (hp : 1 ≤ p) (hα : 0 < α) (hα' : α ≤ 1) (hk : IsCompact K) (hne : K.Nonempty) :
    ∃ B : ℝ≥0, ∀ᶠ n in atTop,
      (∀ o : K, (∫⁻ f, ENNReal.ofReal (|f o|^p) ∂(law n (W n) (A n) : Measure Passage)) ≤ B) ∧
      ∀ x y : K, (∫⁻ f, ENNReal.ofReal (dist (f x) (f y)^p)
        ∂(law n (W n) (A n) : Measure Passage)) ≤
          ENNReal.ofReal (B*dist (x:R4up) (y:R4up)^(α*p)) := by
  obtain ⟨C,hC,hg⟩ := h K hk hne
  let B : ℝ≥0 := ⟨(81*C)^p,by positivity⟩
  refine ⟨B,?_⟩
  filter_upwards [hg] with n hn
  refine ⟨fun o => ?_,hn.increment hp hC.le hα hα'⟩
  rw [ENNReal.coe_nnreal_eq]
  exact (hn.anchor hp hC.le o).trans (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow hC.le (by linarith) (by linarith)))

theorem GridMoments.tight (h : GridMoments W A p α)
    (hp : 1 ≤ p) (hα : 0 < α) (hα' : α ≤ 1) (hq : 4 < α*p) :
    IsTightMeasureSet (range fun n => (law n (W n) (A n) : Measure Passage)) := by
  apply isTightMeasureSet_of_local_increment_moments (d := 4) (by decide) _ coordinates
    (fun n => law n (W n) (A n)) p (α*p) (zero_lt_one.trans_le hp) (by norm_num; exact hq)
  intro K hk hne
  obtain ⟨B,hb⟩ := h.local_bounds hp hα hα' hk hne
  obtain ⟨o,ho⟩ := hne
  exact ⟨⟨o,ho⟩,B,hb.mono (fun _ h => ⟨h.1 _,h.2⟩)⟩

theorem GridMoments.subsequence (h : GridMoments W A p α)
    (hp : 1 ≤ p) (hα : 0 < α) (hα' : α ≤ 1) (hq : 4 < α*p) :
    ∃ (ν : FieldLaw) (k : ℕ → ℕ), StrictMono k ∧
      Tendsto (fun j => law (k j) (W (k j)) (A (k j))) atTop (𝓝 ν) :=
  exists_subseq_tendsto_of_tight _ (h.tight hp hα hα' hq)

end
end KPZ.Intrinsic
