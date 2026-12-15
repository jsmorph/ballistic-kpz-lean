module

public import KPZ.Matching.Bounds
public import KPZ.Fields.Scales
public import KPZ.Calibration.RegularWidth

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

namespace Bounds

variable {μ : Modulus} {ξ ξ' w₀ : ℝ} {d ℓ : ℕ} {S : Set ℝ} {w : Window}

theorem ratio_one (d : ℕ) : ratio d ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem ratio_small (A : Small μ ξ ξ' w₀) : ∀ᶠ d : ℕ in atTop, ratio d ≤ A.e :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 from by norm_num)).inv_tendsto_atTop.eventually
    (ge_mem_nhds A.pos)

theorem ample (d : ℕ) :
    ∀ᶠ ℓ : ℕ in atTop, 1 ≤ ratio d*beta (2^ℓ) ∧ 1 ≤ ratio d*spatialWidth (2^ℓ) := by
  have hg := Fields.beta_growth
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ≥0) < 2 from by norm_num)
  exact (((hg.tendsto.comp ht).const_mul_atTop (ratio_pos d)).eventually (eventually_ge_atTop 1)).and
    ((((spatialWidth_tendsto hg).comp ht).const_mul_atTop (ratio_pos d)).eventually
      (eventually_ge_atTop 1))

theorem ratio_eq (hd : d ≤ ℓ) : ((2:ℕ)^(ℓ-d):ℝ) = ratio d * (2:ℝ≥0)^ℓ := by
  unfold ratio
  rw [inv_mul_eq_div,eq_div_iff (by positivity)]
  push_cast
  rw [← pow_add,Nat.sub_add_cancel hd]

theorem scaled_cut (h : ∀ q : ℚ, (q:ℝ) ∈ S) (ℓ : ℕ) (q : ℚ) :
    q * ((2:ℝ≥0)^ℓ:ℝ) ∈ Band.cuts S := by
  simpa using Band.subset_cuts S (h (q*2^ℓ))

structure Level (A : Small μ ξ ξ' w₀) (S : Set ℝ) (w : Window) (d ℓ : ℕ) : Prop where
  depth : ratio d ≤ A.e
  count : S.Countable
  rational : ∀ q : ℚ, (q:ℝ) ∈ S
  score : 1 ≤ ratio d*beta (2^ℓ)
  span : 1 ≤ ratio d*spatialWidth (2^ℓ)
  high : 1 ≤ ℓ
  above : d ≤ ℓ
  radius : w.radius = 2^ℓ
  height : w.height = 2^(ℓ-d)
  width : w.width = ⌊D μ*spatialWidth (2^ℓ)⌋₊
  gate : w.gate = ⌊w₀*spatialWidth (2^ℓ)⌋₊

namespace Level

variable {A : Small μ ξ ξ' w₀} (h : Level A S w d ℓ)

def spec : Scale where
  μ := μ
  r := 2^ℓ
  S := Band.cuts S
  pos := by positivity
  cuts := scaled_cut h.rational ℓ
  ξ := ξ
  ξ' := ξ'
  w₀ := w₀
  h := ratio d
  e := A.e
  τ := ratio d
  t := A.t
  s := A.s
  ξ_pos := A.ξ_pos
  ξ_le := A.ξ_le
  ξ_small := A.ξ_small
  gate_pos := A.gate_pos
  gate_small := A.gate_small
  tiny := ratio_pos d
  window := le_rfl
  small := h.depth
  fine := A.fine
  short := A.short
  near := A.near
  close := A.close
  height := by
    simpa [ratio] using scaled_cut h.rational ℓ (((2:ℚ)^d)⁻¹)
  neg_height := by
    simpa [ratio] using scaled_cut h.rational ℓ (-((2:ℚ)^d)⁻¹)
  score := h.score
  width := h.span

theorem fine : h.spec.Fine :=
  ⟨A.gap,A.gateway,A.transfer,A.move,A.motion,A.smooth⟩

theorem dyadic : Dyadic h.spec w ℓ := by
  refine ⟨⟨?_,?_,h.width,h.gate⟩,h.high,rfl⟩
  · change (w.radius:ℝ) = ((2:ℝ≥0)^ℓ:ℝ)
    simp [h.radius]
  · rw [h.height]
    rw [Nat.cast_pow]
    exact ratio_eq h.above

end Level
end Bounds

end
end KPZ.Matching
