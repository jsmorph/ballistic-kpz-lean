module

public import KPZ.Turns.Transition

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

variable {i n : ℕ} {w d : ℤ} {ζ θ P u r : ℝ}

theorem panel_width (A : Setup α) (T : ℕ) (hδ : 0 < δ) (hη : 0 < η) (hη' : η ≤ 1)
    (hd : 0 < d) (hζ : (T:ℝ)+2 ≤ d*ζ) :
    ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, δ*2^i ≤ (n:ℝ) → n ≤ T*duration i →
    ∃ w : ℤ, 0 < w ∧ δ/d*Dyad.radius α i ≤ w ∧ (w:ℝ) ≤ ζ*Dyad.radius α i ∧
      n*angle α i+η*Dyad.radius α i ≤ (d:ℝ)*w ∧
      (d:ℝ)*w ≤ n*angle α i+2*η*Dyad.radius α i := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  filter_upwards [((radius_large A.alpha A.half).const_mul_atTop hη).eventually_ge_atTop
    (d:ℝ)] with i hi n hn hn'
  let W := Dyad.radius α i
  let v := angle α i
  have hW : 0 < W := Dyad.radius_pos _ _
  have hv : 0 < v := angle_pos _ _
  have ht : (n:ℝ) ≤ T*2^i := by simpa using Nat.cast_le (α := ℝ) |>.mpr hn'
  have hs : (2:ℝ)^i*v = W := rfl
  have h₁ : δ*W ≤ n*v := by
    rw [← hs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn hv.le
  have h₂ : n*v ≤ T*W := by
    rw [← hs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht hv.le
  let w := ⌈(n*v+η*W)/(d:ℝ)⌉
  have hw : n*v+η*W ≤ (d:ℝ)*w := (div_le_iff₀' hd').mp (Int.le_ceil _)
  have hw' : (d:ℝ)*w ≤ n*v+2*η*W := by
    have h : (w:ℝ)-1 < (n*v+η*W)/d := by linarith only [Int.ceil_lt_add_one ((n*v+η*W)/d)]
    change (d:ℝ) ≤ η*W at hi
    linarith only [(lt_div_iff₀' hd').mp h,hi]
  have hw₀ : δ/d*W ≤ (w:ℝ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀' hd']
    linarith only [h₁,hw,mul_pos hη hW]
  refine ⟨w,by exact_mod_cast (lt_of_lt_of_le (by positivity) hw₀ : (0:ℝ) < w),hw₀,?_,hw,hw'⟩
  rw [← mul_le_mul_iff_right₀ hd',← mul_assoc]
  exact hw'.trans (by linarith only [h₂,mul_le_mul_of_nonneg_right hη' hW.le,
    mul_le_mul_of_nonneg_right hζ hW.le])

theorem required_tilt (hθ : 0 < θ) (hP : 0 < P) (hδ : 0 < δ) (hn : n ≤ T*duration i)
    (hd : (d:ℝ)*w ≤ n*angle α i+2*η*Dyad.radius α i)
    (hu : θ*(2*P*η+δ*T) < u)
    (he : speed+(P*amplitude α i/Dyad.radius α i)*angle α i-δ*price α i ≤
        tiltSpeed (P*amplitude α i/Dyad.radius α i)) :
    let z := θ/amplitude α i
    let p := P*amplitude α i/Dyad.radius α i
    z*speed*n+(z*p*w*d-u) < z*n*tiltSpeed p := by
  intro z p
  have ha := amplitude_pos α i
  have hW := Dyad.radius_pos α i
  have hz : 0 < z := div_pos hθ ha
  have hp : 0 < p := div_pos (mul_pos hP ha) hW
  have h₁ : z*p*Dyad.radius α i = θ*P := by unfold z p; field_simp
  have h₂ : z*n*price α i ≤ θ*T := by
    have ht : (n:ℝ) ≤ T*2^i := by simpa using Nat.cast_le (α := ℝ) |>.mpr hn
    unfold price z
    field_simp
    rwa [mul_comm]
  change speed+p*angle α i-δ*price α i ≤ tiltSpeed p at he
  linarith only [hu,mul_le_mul_of_nonneg_left he (show 0 ≤ z*n by positivity),
    mul_le_mul_of_nonneg_left hd (mul_pos hz hp).le,
    congrArg (η * ·) h₁,mul_le_mul_of_nonneg_left h₂ hδ.le]

theorem panel_rate (α : ℝ) (i : ℕ) (hθ : 0 < θ) (hP : 0 < P)
    (hw : δ*Dyad.radius α i ≤ w) (hw' : (w:ℝ) ≤ Dyad.radius α i) :
    let b := θ/amplitude α i*(P*amplitude α i/Dyad.radius α i)*w
    θ*P*δ ≤ b ∧ b ≤ θ*P := by
  have ha := amplitude_pos α i
  have hW := Dyad.radius_pos α i
  have h : θ/amplitude α i*(P*amplitude α i/Dyad.radius α i) = θ*P/Dyad.radius α i :=
    by field_simp
  dsimp only
  rw [h]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hw (by positivity))
    exact le_of_eq (by field_simp)
  apply (mul_le_mul_of_nonneg_left hw' (by positivity)).trans
  exact (div_mul_cancel₀ _ hW.ne').le

end
end KPZ.Turns
