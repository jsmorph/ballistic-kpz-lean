module

public import KPZ.Trace.Conditions

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Real Filter Topology Savings
noncomputable section

open scoped NNReal

variable {F W U G M C θ τ δ : ℝ} {D b R L N m A r K k : ℕ}

theorem large_ratio (x : ℝ) (hθ : 0 < θ) :
    ∃ a : ℝ, 1 ≤ a ∧ x/a ≤ θ := by
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_const_div_atTop_nhds_zero_nat x).eventually_le_const hθ)).exists
  exact ⟨n,by exact_mod_cast hn,he⟩

theorem time_length (D : ℕ) (hn : 1 ≤ N) :
    ((D*N:ℕ):ℝ)+1 ≤ (D+1:ℝ)*N := by
  rw [Nat.cast_mul,add_mul,one_mul]
  gcongr
  exact_mod_cast hn

theorem tube_rate (hM : 0 ≤ M) (hU : 0 < U) (hw : 0 < W)
    (hh : (b:ℝ)*G*(2*M)/U ≤ θ/2) (hs : (L:ℝ) ≤ G*W*N) :
    (b:ℝ) * (L * (2*M/(U*W))) ≤ θ/2*N := by
  calc
    _ ≤ (b:ℝ) * (G*W*N * (2*M/(U*W))) := by gcongr
    _ = ((b:ℝ)*G*(2*M)/U)*N := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)

theorem rare_rate (hd : 0 < δ) (hθ : 0 < θ) (D b R : ℕ) :
    ∀ᶠ A in atTop, ∀ N : ℕ, 1 ≤ N →
      24*b*(R+1:ℝ)^2*((D*N:ℕ)+1:ℝ)*mass δ A ≤ θ/2*N := by
  have hx := (mass_limit hd).const_mul (24*b*(R+1:ℝ)^2*(D+1))
  rw [mul_zero] at hx
  filter_upwards [hx.eventually_le_const (half_pos hθ)] with A ha N hn
  have hm : 0 ≤ mass δ A := by unfold mass; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg N))
  rw [mul_right_comm _ (mass δ A),mul_assoc _ ((D:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (time_length D hn)
    (by positivity)) hm

theorem lowerOrder_nonneg (R b m : ℕ) (hτ : 0 ≤ τ) (H : ℝ≥0) (hc : 0 < C) (M : ℝ) :
    0 ≤ lowerOrder R b m τ H C M := by
  have hp := padding_pos m hτ
  have hf := factor_nonneg R b
  have hh := collisionRate_nonneg (clearance m τ H) M
  unfold lowerOrder
  positivity

theorem scale_rate {L' : ℝ} (hf : 1 ≤ F) (hl : 3*L'/F ≤ θ/4) (N : ℕ) :
    L'*(F*((N:ℝ)/F^2)+2*N/F) ≤ θ/4*N := by
  have hp : 0 < F := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg N))
  exact le_of_eq (by field_simp; ring)

theorem sign_rate {B : ℝ} (hb : 0 ≤ B) (hK : 0 < K) (hr : 0 < r) (hsmall : 2*B/K ≤ θ/4)
    (hk : (k:ℝ) ≤ 1 + N / ((K:ℝ)*r)) :
    B*(2*(r:ℝ)*k) ≤ 2*B*r+θ/4*N := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2*(r:ℝ))) hb)
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg N)) _)
  exact le_of_eq (by field_simp)

theorem fixed_rate {P B : ℝ} (hp : 0 ≤ P) (hθ : 0 < θ) (D : ℕ)
    (hA : 0 < A) (ha : 2*P*(D+1:ℝ)/A ≤ θ/4) (r : ℕ) :
    ∀ᶠ N : ℕ in atTop, P*(1+((D*N:ℕ)+1:ℝ)/(A/2:ℝ)) + 2*B*r ≤ (θ/4+θ/4)*N := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_const_div_atTop_nhds_zero_nat (P+2*B*r)).eventually_le_const
      (by positivity : 0 < θ/4)] with N hn ht
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  rw [div_le_iff₀ hn'] at ht
  have hu : P*(((D*N:ℕ)+1:ℝ)/(A/2:ℝ)) ≤ θ/4*N := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg N))
    rw [show 2*P*((D:ℝ)+1)/A*N = P*(((D:ℝ)+1)*N/(A/2:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (time_length D hn) (by positivity)) hp
  linarith only [hu,ht]

end
end KPZ.Trace
