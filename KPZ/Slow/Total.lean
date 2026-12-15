module

public import KPZ.Slow.Series

@[expose] public section

namespace KPZ.SlowIntervals

open MeasureTheory Set Filter Penalty Road Local Junction Tests Activation Trials Access
open scoped Classical
noncomputable section

variable {c : Setup} {J P T B t R r Q m N i : ℕ} {z x : Point} {ω : Inputs}
  {k : ℤ} {H p A v u L ε : ℝ} {Z : Finset Point} {S : Set Point} {G D : Inputs → ℝ}
variable {Y : Inputs → ℤ → ℤ} {start₀ a j d : ℕ} {F : ℕ → ℝ} {b δ : ℝ}

variable {W : ∀ j, Window c Y T B t R m (a+j*m) L}

variable {η : ℝ}

theorem gain_bound (hF : Monotone F) (h₀ : F 0 = 0) (h₁ : F (N+1) ≤ d*N)
    (hT : 0 < T) (hA : 0 < A) (hd : 2*d ≤ A*(ε/4))
    {I : Finset ℕ} (hi : I ⊆ Finset.range (N/T)) :
    (∑ i ∈ I, gain F T i/(A*T))*T ≤ ε/4*N := by
  have h := (Finset.sum_le_sum_of_subset_of_nonneg hi (fun i _ _ =>
    gain_nonneg hF T i)).trans ((gain_sum hF h₀ hT N).trans
      (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
  rw [← Finset.sum_div,mul_comm,← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [← mul_assoc] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg N))
  exact (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg T)).trans_eq (by ring)

theorem summarize {I : Finset ℕ} {x y : ℕ → ℝ} {Z : ℝ}
    (h₁ : (∑ i ∈ I, x i)*T ≤ ε/4*N)
    (h₂ : (∑ i ∈ I, y i)*T ≤ ε/4*N)
    (h₃ : ∑ i ∈ I, (1-x i-y i) ≤ a + Z)
    (h₄ : (a:ℝ)*T ≤ ε/4*N) (h₅ : (T:ℝ)*Z ≤ ε/4*N) :
    (I.card:ℝ)*T ≤ ε*N := by
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h₃
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) T),h₄,h₅]

namespace Parameters

variable (h : Parameters J P T B t R r Q b v H u A)
include h

theorem total_rare (W : ∀ j, Window c Y T B t R m (a+j*m) L) (hN : m*T ≤ N)
    (hn : 0 < N) (hε : 0 < ε) (hη : 0 < η) (he : rate R Q L r ≤ ε*η/32) :
    (inputs c.Λ).real {ω | ε/4*N ≤ T*total W P r Q v u N ω} ≤ η/4 := by
  have hb := h.total_bound W hN (by positivity) he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ε/4*N)
  apply (mul_meas_ge_le_integral_of_nonneg
    ((total_nonneg W P r Q v u N).mono fun ω hω =>
      mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hω)
    ((total_int W P r Q v u N).const_mul _) _).trans
  rw [integral_const_mul]
  exact hb.trans_eq (by ring)

theorem upper (W : ∀ j, Window c Y T B t R m (a+j*m) L) (hm : 0 < m)
    (hd : 2*d ≤ A*(ε/4)) (h₄ : (a:ℝ)*T ≤ ε/4*N) :
    ∀ᵐ ω ∂inputs c.Λ, Panels.steps (Y ω) → Panels.DebitBound c P ω (Y ω) N (d*N) →
      T*∑ i ∈ Finset.range (N/T), ind (missed c P T B t R r Q v u H
        (place c (Y ω) T B i)) ω ≤ ε/4*N →
      T*total W P r Q v u N ω ≤ ε/4*N →
      (↑(Trace.slow c (Y ω) b N T).card:ℝ)*T ≤ ε*N := by
  filter_upwards [h.net W hm] with ω hω hy hD h₁ h₅
  obtain ⟨F,hF,h₀,hₙ,hC⟩ := hD
  have hi : Trace.slow c (Y ω) b N T ⊆ Finset.range (N/T) := Finset.filter_subset _ _
  refine summarize (x := fun i => ind (missed c P T B t R r Q v u H
    (place c (Y ω) T B i)) ω) ?_ (gain_bound hF h₀ hₙ h.time_pos h.positive hd hi)
    (hω N F hy hF hC) h₄ h₅
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h₁
  apply Finset.sum_le_sum_of_subset_of_nonneg hi
  intro i _ _
  rw [ind_eq]
  split <;> norm_num

end Parameters

end
end KPZ.SlowIntervals
