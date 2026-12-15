module

public import KPZ.RoadUpper.Piece

@[expose] public section

namespace KPZ.RoadUpper

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad Barrier
open scoped Witness

variable {α r s t p q : ℝ} {i j n h H R : ℕ} {x y z : ℤ} {ω : Sample n} {D : Box}

open Separation hiding duration

variable {σ v δ C : ℝ} {a : PriceScales} {w : ℕ → ℝ} {J k Λ : ℕ}

open Road

variable {u B W : ℝ} {M N m : ℕ}

variable {d : ℕ} {T : ℝ}

theorem span_half (hJ : 0 < J) (j : ℕ) :
    ∃ d : ℕ, duration j ≤ d ∧ 2*d = duration (j+J) := by
  refine ⟨duration (j+J-1),pow_le_pow_right₀ (by norm_num) (by omega),?_⟩
  rw [duration,← pow_succ',show j+J-1+1 = j+J by omega,duration]

theorem bandwidth (hδ : 0 < δ) (hs : 0 < s) (hv : δ*angle α j ≤ v) (hv' : v ≤ angle α j)
    (hu : v/2 ≤ u) (hB : 1 ≤ Dyad.radius α j)
    (hT' : 2000*(B+2+2^J) ≤ T*δ*s)
    (hd : 2*d = duration (j+J)) (hn : T*2^j ≤ N) :
    B*Dyad.radius α j+2+v*(2*d) ≤ N*u*s/1000 := by
  have ha := angle_pos α j
  have hd' : (2:ℝ)*d = 2^J*2^j := by
    rw [← pow_add,add_comm,← cast_duration,← hd]
    push_cast
    rfl
  have he : v*(2*d) ≤ 2^J*Dyad.radius α j := by
    rw [hd',Dyad.radius,mul_comm v,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hv' (by positivity)
  have hh : T*δ*s*Dyad.radius α j ≤ 2*(N*u*s) := by
    have hk := mul_le_mul hn (hv.trans (by linarith only [hu] : v ≤ 2*u))
      (mul_pos hδ ha).le (Nat.cast_nonneg _)
    unfold Dyad.radius
    linarith only [mul_le_mul_of_nonneg_right hk hs.le]
  linarith only [he,hh,hB,mul_le_mul_of_nonneg_right hT' (Dyad.radius_pos α j).le]

theorem choice (a : PriceScales) (h : Widths Λ a.f w) (k : ℕ)
    (hv : discount a*angle α j ≤ w (k+1)) (hs : a.H ≤ discount a*Dyad.radius α j)
    (hT : 1 ≤ T) (hn : (a.M:ℝ) ≤ T*2^j) :
    ∃ (N : ℕ) (u : ℝ), T*2^j ≤ N ∧ (N:ℝ) ≤ 2*(T*2^j) ∧
      Admissible a.M N u ∧ Band a.δ w k u ∧ a.H ≤ N*w (k+1) := by
  have hm := a.params.mesh
  obtain ⟨N,hN,h₁,h₂⟩ := time_rounding hm hn
  have hl : (2:ℝ)^j ≤ N := (le_mul_of_one_le_left (by positivity) hT).trans h₁
  have h₃ : a.H ≤ N*w (k+1) := by
    rw [Dyad.radius,mul_left_comm] at hs
    exact hs.trans (mul_le_mul hl hv (mul_pos (discount_pos _) (angle_pos _ _)).le (by positivity))
  have h₄ : 10*a.M ≤ a.δ*w (k+1)*N := by
    rw [mul_right_comm,mul_assoc]
    exact a.fine.trans (mul_le_mul_of_nonneg_left h₃ a.spacing.pos.le)
  have hp : 0 < N := Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hl)
  obtain ⟨u,hu,hb,_⟩ := rounded_band h a.spacing hm hp hN h₄
  exact ⟨N,u,h₁,h₂,hu,hb,h₃⟩


theorem eligible (hΛ : 0 < Λ) (hw : Widths Λ a.f w) (hJ : 0 < J)
    (hC : C*(1+a.s) ≤ a.ratio)
    (hT : (2:ℝ)^J ≤ T) (hT' : 2000*(B+2+2^J) ≤ T*discount a*a.s)
    (hl : discount a*angle α j ≤ w (k+1)) (hu : w (k+1) ≤ angle α j)
    (h₀ : 1 ≤ Dyad.radius α j) (h₁ : a.H ≤ discount a*Dyad.radius α j)
    (h₂ : 2 ≤ a.s*(discount a*Dyad.radius α j)) (h₃ : (a.M:ℝ) ≤ 2^j)
    (h : ∀ n : ℕ, duration (j+J) ≤ 2*n → n ≤ duration (j+J) →
      MeshCharge Λ n B (Dyad.radius α j) (a.s/2) C (level a.f (k+1)) (w (k+1))) :
    ∃ (N : ℕ) (u : ℝ), (N:ℝ) ≤ 2*(T*2^j) ∧ Eligible a Λ w k N u := by
  have hT₀ := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hT
  obtain ⟨N,u,hN,hN',ha,hb,he⟩ := choice a hw k hl h₁ hT₀
    (h₃.trans (le_mul_of_one_le_left (by positivity) hT₀))
  refine ⟨N,u,hN',ha,hb,he,?_⟩
  obtain ⟨d,hd,hd'⟩ := span_half hJ j
  obtain ⟨hu₀,hu'⟩ := hb.fits hw a.spacing
  have hu₁ : w (k+1)/2 ≤ u := by linarith only [hu₀,hw.pos (k+1)]
  have hr := bandwidth (discount_pos a) a.params.positive hl hu hu₁ h₀ hT' hd' hN
  have hv : 2 ≤ a.s*(d*w (k+1)) := by
    rw [Dyad.radius,mul_left_comm (discount a)] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (by simpa using (Nat.cast_le (α := ℝ)).mpr hd) hl
        (mul_pos (discount_pos _) (angle_pos _ _)).le (Nat.cast_nonneg _)) a.params.positive.le)
  have hn : 2*d ≤ N := by
    rw [hd']
    apply (Nat.cast_le (α := ℝ)).mp
    rw [cast_duration,add_comm,pow_add]
    exact (mul_le_mul_of_nonneg_right hT (by positivity)).trans hN
  refine (period_bound hΛ a.params ha ((duration_pos _).trans_le hd) hu' hv
    (hu.trans (angle_one _ _)) hn hr (fun n hn hn' => h n (by omega) (by omega))).trans ?_
  · rw [PriceScales.rate]
    linarith only [mul_le_mul_of_nonneg_right hC (mul_nonneg
      (level_pos a.factor (k+1)).le (Nat.cast_nonneg N))]

end
end KPZ.RoadUpper
