module

public import KPZ.Slow.Probability

@[expose] public section

namespace KPZ.SlowIntervals

open MeasureTheory Set Filter Penalty Road Local Junction Tests Activation Trials Access
open scoped Classical
noncomputable section

variable {c : Setup} {J P T B t R r Q m N i : ℕ} {z x : Point} {ω : Inputs}
  {k : ℤ} {H p A v u L ε : ℝ} {Z : Finset Point} {S : Set Point} {G D : Inputs → ℝ}
variable {Y : Inputs → ℤ → ℤ} {start₀ a j d : ℕ} {F : ℕ → ℝ} {b δ : ℝ}
variable {K M : ℕ} {f : Filter ℕ} {C : ℕ → Setup} {η : ℝ}

theorem interior (hb : 0 < b) (hx : ∃ x ∈ Hull.attainable f C P, b < |x.1|) :
    ∃ v : ℝ, b < v ∧ Realize.Interior f C P v := by
  obtain ⟨⟨x,y⟩,hx,h⟩ := hx
  change b < |x| at h
  obtain ⟨v,hv,hv'⟩ := exists_between h
  refine ⟨v,hv,?_⟩
  have h₁ := abs_of_pos (hb.trans hv)
  rcases le_total 0 x with hx'|hx'
  · exact ⟨_,hx,by rwa [h₁,← abs_of_nonneg hx']⟩
  exact ⟨_,Hull.reflect hx,by rwa [h₁,← abs_of_nonpos hx']⟩

theorem bin_width (hm : 32 ≤ M) (hr : M ≤ r) :
    32*(r/M) ≤ r ∧ r ≤ (2*M)*(r/M) := by
  have h₁ := Nat.div_mul_le_self r M
  have h₂ := Nat.lt_mul_div_succ r (show 0 < M by omega)
  have h₃ := Nat.le_div_iff_mul_le (show 0 < M by omega) |>.mpr
    (show 1*M ≤ r by simpa using hr)
  have h₄ := Nat.mul_le_mul_left M h₃
  have h₅ := Nat.mul_le_mul_right (r/M) hm
  rw [mul_comm] at h₁
  rw [Nat.mul_add,mul_one] at h₂
  rw [mul_assoc]
  omega

theorem compare_speed (h : 16*v+1 ≤ (v-b)*M) (hv : b < v)
    (hB : M*B ≤ T) (ht : T = t+16*B) : b*T+B ≤ v*t := by
  have h₁ : (M:ℝ)*B ≤ T := by exact_mod_cast hB
  have h₂ : (T:ℝ) = t+16*B := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) B),
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hv.le),congrArg (v*·) h₂]

theorem scales (hs : Spacing J P) (hK : 0 < K) (hv : b < v) (hR : v ≤ R) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ H > (0:ℝ), ∀ A > (0:ℝ), ∃ u : ℝ,
      ∀ᶠ r : ℕ in atTop, ∃ B t : ℕ,
        Parameters J P (K*r) B t R r Q b v H u A ∧ r ≤ (K+2)*t ∧ t ≤ (K+2)*r := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((16*v+1)/(v-b))
  let M := max m 32
  have hm' : 32 ≤ M := le_max_right _ _
  have h : 16*v+1 ≤ (v-b)*M := by
    apply ((div_lt_iff₀' (sub_pos.mpr hv)).mp hm).le.trans
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_left _ _)) (sub_nonneg.mpr hv.le)
  refine ⟨K*(2*M),by have : 0 < M := by omega
                     positivity,fun H hH A hA => ⟨A*K+2*H+1,?_⟩⟩
  have hM : 0 < M := by omega
  let d := 2*J + margin 2 P + nodeRadius P + 1
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (d*M)] with r hr hd
  let B := r/M
  let t := K*r-16*B
  obtain ⟨h₁,h₂⟩ := bin_width hm' hr
  have hb : d ≤ B := (Nat.le_div_iff_mul_le hM).mpr hd
  unfold d at hb
  change 32*B ≤ r at h₁
  have h₃ := Nat.le_mul_of_pos_left r hK
  have h₄ : K*r = t+16*B := by unfold t; omega
  refine ⟨B,t,⟨hs,by omega,by omega,by omega,h₄,by omega,?_,by omega,hR,?_,hA,?_⟩,?_,?_⟩
  · rw [mul_assoc]; exact Nat.mul_le_mul_left _ h₂
  · exact compare_speed h hv ((Nat.mul_div_le r M).trans h₃) h₄
  · have h₅ : (B:ℝ) ≤ r := by exact_mod_cast (show B ≤ r by omega)
    push_cast
    linarith only [mul_le_mul_of_nonneg_left h₅ hH.le]
  · rw [add_mul]; omega
  · rw [add_mul]; omega

end
end KPZ.SlowIntervals
