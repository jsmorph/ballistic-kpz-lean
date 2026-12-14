module

public import KPZ.Response.Brownian

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

def currentAt (x : Line) (u : ℚ → ℝ) := ⨆ z : ℚ, x z + u z

def drift (p : ℝ) (z : ℚ) := p * (z:ℝ)

def cutDrift (p : ℝ) (k : ℕ) (z : ℚ) := p * clipPosition k z

@[fun_prop] theorem measurable_currentAt (u : ℚ → ℝ) :
    Measurable (fun x => currentAt x u) :=
  Measurable.iSup fun i => (measurable_pi_apply i).add measurable_const

def Envelope (x : Line) (r : ℝ) : Prop :=
  -r ≤ x 0 ∧ ∀ z : ℚ, x z + 2 * |(z:ℝ)| ≤ r

variable {x : Line} {r p : ℝ} {k : ℕ} {u : ℚ → ℝ}

theorem Envelope.nonneg (h : Envelope x r) : 0 ≤ r := by
  have h₀ := h.2 0
  simp at h₀
  linarith [h.1]

theorem Envelope.upper (h : Envelope x r) (hu : ∀ z : ℚ, |u z| ≤ |(z:ℝ)|) (z : ℚ) :
    x z + u z ≤ r - |(z:ℝ)| := by
  linarith [h.2 z, (le_abs_self _).trans (hu z)]

theorem Envelope.le_current (h : Envelope x r) (hu : ∀ z : ℚ, |u z| ≤ |(z:ℝ)|) (z : ℚ) :
    x z + u z ≤ currentAt x u := by
  apply le_ciSup _ z
  refine ⟨r,?_⟩
  rintro _ ⟨w,rfl⟩
  exact (h.upper hu w).trans (sub_le_self _ (abs_nonneg _))

theorem Envelope.bound (h : Envelope x r) (hu : ∀ z : ℚ, |u z| ≤ |(z:ℝ)|) :
    |currentAt x u| ≤ r := by
  have h₀ := hu 0
  simp at h₀
  rw [abs_le]
  constructor
  · exact h.1.trans (by simpa [h₀] using h.le_current hu 0)
  · exact ciSup_le fun z => (h.upper hu z).trans (sub_le_self _ (abs_nonneg _))

theorem drift_bound (hp : |p| ≤ 1) (z : ℚ) : |drift p z| ≤ |(z:ℝ)| := by
  rw [drift,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hp

theorem cutDrift_bound (hp : |p| ≤ 1) (k : ℕ) (z : ℚ) :
    |cutDrift p k z| ≤ |(z:ℝ)| := by
  rw [cutDrift,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans (clipPosition_bound _ _)

private theorem Envelope.compare {v : ℚ → ℝ} {a : ℝ} (h : Envelope x r)
    (hu : ∀ z : ℚ, |u z| ≤ |(z:ℝ)|) (hv : ∀ z : ℚ, |v z| ≤ |(z:ℝ)|)
    (ha : 0 ≤ a) (he : ∀ z : ℚ, |(z:ℝ)| ≤ 2*r → |u z - v z| ≤ a) :
    currentAt x u ≤ currentAt x v + a := by
  apply ciSup_le
  intro z
  rcases le_total |(z:ℝ)| (2*r) with hz|hz
  · linarith [(abs_le.mp (he z hz)).2, h.le_current hv z]
  · linarith [h.upper hu z,(abs_le.mp (h.bound hv)).1]

theorem Envelope.drift_error (h : Envelope x r) (hp : |p| ≤ 1) (hk : 0 < k) :
    |currentAt x (cutDrift p k) - currentAt x (drift p)| ≤
      32 * |p| * r^4 / (k:ℝ)^6 := by
  have hr := h.nonneg
  have ha : 0 ≤ 32 * |p| * r^4 / (k:ℝ)^6 := by positivity
  have he (z : ℚ) (hz : |(z:ℝ)| ≤ 2*r) :
      |cutDrift p k z - drift p z| ≤ 32 * |p| * r^4 / (k:ℝ)^6 := by
    rcases le_total |(z:ℝ)| ((k:ℝ)^2) with hw|hw
    · rw [cutDrift,drift,clipPosition_eq hw,sub_self,abs_zero]
      exact ha
    rw [cutDrift,drift,← mul_sub,abs_mul,le_div_iff₀ (by positivity)]
    have hs : |clipPosition k z - z| ≤ 4*r :=
      (abs_sub _ _).trans (by linarith [clipPosition_bound k z])
    have ht : (k:ℝ)^6 ≤ (2*r)^3 := by
      rw [show 6 = 2*3 by rfl,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (hw.trans hz) 3
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hs (abs_nonneg p)) ht
      (by positivity) (by positivity)).trans_eq (by ring)
  rw [abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add'.mpr (h.compare (cutDrift_bound hp k) (drift_bound hp) ha he)
  · apply sub_le_iff_le_add'.mpr
    exact h.compare (drift_bound hp) (cutDrift_bound hp k) ha
      (fun z hz => (abs_sub_comm _ _).le.trans (he z hz))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Line}

/-- At time one, the drift identity and the fourth-moment part of the
continuum current estimate for the input plus the kernel. -/
structure DriftLaw (μ : Measure Ω) (X : Ω → Line) : Prop where
  measurable : Measurable X
  moments : ∃ R : Ω → ℝ, MemLp R 4 μ ∧ ∀ᵐ ω ∂μ, Envelope (X ω) (R ω)
  mean : ∀ p : ℝ, |p| ≤ 1 → (∫ ω, currentAt (X ω) (drift p) ∂μ) = p^2/4

/-- The two drifts ±2 control competitors for every drift of absolute value ≤1. -/
theorem DriftLaw.of_currents (hX : Measurable X)
    (h₀ : MemLp (fun ω => X ω 0) 4 μ)
    (hs : ∀ p : ℝ, |p| = 2 → MemLp (fun ω => currentAt (X ω) (drift p)) 4 μ ∧
      ∀ᵐ ω ∂μ, BddAbove (Set.range fun z => X ω z + drift p z))
    (hm : ∀ p : ℝ, |p| ≤ 1 → (∫ ω, currentAt (X ω) (drift p) ∂μ) = p^2/4) :
    DriftLaw μ X := by
  obtain ⟨hpos,hpos'⟩ := hs 2 (by norm_num)
  obtain ⟨hneg,hneg'⟩ := hs (-2) (by norm_num)
  refine ⟨hX,⟨_,(h₀.norm.add hpos.norm).add hneg.norm,?_⟩,hm⟩
  filter_upwards [hpos',hneg'] with ω h₁ h₂
  constructor
  · simp only [Pi.add_apply,Real.norm_eq_abs]
    linarith [neg_le_abs (X ω 0),abs_nonneg (currentAt (X ω) (drift 2)),
      abs_nonneg (currentAt (X ω) (drift (-2)))]
  intro z
  have hp : X ω z + 2*(z:ℝ) ≤ currentAt (X ω) (drift 2) := le_ciSup h₁ z
  have hn : X ω z + (-2)*(z:ℝ) ≤ currentAt (X ω) (drift (-2)) := le_ciSup h₂ z
  simp only [Pi.add_apply,Real.norm_eq_abs]
  rcases le_total 0 (z:ℝ) with hz|hz
  · rw [abs_of_nonneg hz]
    linarith [abs_nonneg (X ω 0),hp.trans (le_abs_self _),
      abs_nonneg (currentAt (X ω) (drift (-2)))]
  · rw [abs_of_nonpos hz]
    linarith [abs_nonneg (X ω 0),hn.trans (le_abs_self _),
      abs_nonneg (currentAt (X ω) (drift 2))]

theorem DriftLaw.finite (h : DriftLaw μ X) (hu : ∀ z : ℚ, |u z| ≤ |(z:ℝ)|) :
    MemLp (fun ω => currentAt (X ω) u) 4 μ := by
  obtain ⟨R,hR,hr⟩ := h.moments
  apply hR.mono ((measurable_currentAt u).comp h.measurable).aestronglyMeasurable
  filter_upwards [hr] with ω hω
  simpa only [Real.norm_eq_abs,Function.comp_apply] using (hω.bound hu).trans (le_abs_self _)

variable [IsProbabilityMeasure μ]

theorem DriftLaw.cut_mean (h : DriftLaw μ X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 0 < k → ∀ p : ℝ, |p| ≤ 1 →
      |(∫ ω, currentAt (X ω) (cutDrift p k) ∂μ) - p^2/4| ≤ C * |p| / (k:ℝ)^6 := by
  obtain ⟨R,hR,hr⟩ := h.moments
  have hi := hR.integrable_norm_pow (p := 4) (by norm_num)
  simp only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] at hi
  refine ⟨32 * ∫ ω, R ω ^ 4 ∂μ,mul_nonneg (by norm_num)
    (integral_nonneg fun _ => by positivity),?_⟩
  intro k hk p hp
  have h₁ := (h.finite (drift_bound hp)).integrable (by norm_num)
  have h₂ := (h.finite (cutDrift_bound hp k)).integrable (by norm_num)
  rw [← h.mean p hp,← integral_sub h₂ h₁]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono_ae (h₂.sub h₁).abs ((hi.const_mul (32 * |p|)).div_const ((k:ℝ)^6))
    (hr.mono fun ω hω => hω.drift_error hp hk)).trans
  rw [integral_div,integral_const_mul]
  exact le_of_eq (by ring)

end Response

end
end KPZ
