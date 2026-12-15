module

public import KPZ.Modulus.Nest

@[expose] public section

namespace KPZ.Modulus

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set

variable {F : Passage} {ν : FieldLaw} {τ σ : Time}
  {a b c d e f g p q r s t u v x x' y y' z α β ε η : ℝ}
  {A B C D H K L M N Q R T U X Y Z : ℝ} {i j n m : ℕ}

theorem depth (hd : 0 < d) (hd' : d ≤ 1) (hτ : τ.val ≤ σ.val) :
    ∃ n : ℕ, canonicalWidth (cut τ n) ≤ 4*d ∧
      (n = 0 ∨ d ≤ canonicalWidth (cut τ n)) ∧
      (n:ℝ) ≤ canonicalWidth σ + log (1/d) := by
  have h : ∃ n : ℕ, canonicalWidth (cut τ n) ≤ 4*d := by
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).eventually_ge_atTop (canonicalWidth τ/(4*d))).exists
    rw [div_le_iff₀ (by positivity),mul_comm] at hn
    exact ⟨n,by rw [width_cut,div_le_iff₀ (by positivity)];exact hn⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  by_cases hn : Nat.find h = 0
  · refine ⟨Or.inl hn,?_⟩
    rw [hn,Nat.cast_zero]
    exact add_nonneg (canonicalWidth_pos _).le (log_nonneg ((one_le_div hd).mpr hd'))
  have hi : d ≤ canonicalWidth (cut τ (Nat.find h)) := by
    have hm := Nat.find_min h (m := Nat.find h - 1) (by omega)
    rw [show Nat.find h = (Nat.find h-1)+1 by omega,cut_succ,width_left]
    exact (le_div_iff₀ (by norm_num)).mpr (by linarith)
  refine ⟨Or.inr hi,?_⟩
  rw [width_cut,le_div_iff₀ (by positivity),mul_comm] at hi
  have hu : (4:ℝ)^Nat.find h ≤ canonicalWidth σ/d :=
    (le_div_iff₀ hd).mpr (hi.trans (width_mono hτ))
  have hl := log_le_log (by positivity) hu
  rw [log_pow,div_eq_mul_one_div _ d,log_mul (canonicalWidth_pos _).ne' (by positivity)] at hl
  have hf : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9]
  linarith only [hl,log_le_sub_one_of_pos (canonicalWidth_pos σ),
    le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (Nat.find h)) hf]

theorem choose_factor (σ τ : Time) (hC : 1 ≤ C) (hp : 1 ≤ p) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ α : Time, σ.val ≤ α.val → α.val ≤ τ.val →
    ∀ M u d : ℝ, 2 ≤ M → 1 ≤ u → 0 < d → d ≤ 1 →
    ∃ n : ℕ, canonicalWidth (cut α n) ≤ 4*d ∧
      d ≤ H*(M+u+log (1/d))*canonicalWidth (cut α n) ∧
      2*M ≤ H*(M+u+log (1/d))*canonicalWidth α ∧
      Budget C p M (u+n) d (H*(M+u+log (1/d))) := by
  obtain ⟨H,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (1+canonicalWidth τ)).and
    ((eventually_ge_atTop (2/canonicalWidth σ)).and
      (eventually_ge_atTop (100*C*(p+16)^p)))).exists
  have hH : 1 ≤ H := (le_add_of_nonneg_right (canonicalWidth_pos _).le).trans h₁
  refine ⟨H,hH,fun α ha hb M u d hM hu hd hd' => ?_⟩
  obtain ⟨n,hw,h',hn⟩ := depth hd hd' hb
  let X := M+u+log (1/d)
  have hl := log_nonneg ((one_le_div hd).mpr hd')
  have hx : 1 ≤ X := by unfold X;linarith
  have hQ := le_mul_of_one_le_left (zero_le_one.trans hx) hH
  have hx' := le_mul_of_one_le_right (zero_le_one.trans hH) hx
  have ha' : 2 ≤ H*canonicalWidth α :=
    ((div_le_iff₀ (canonicalWidth_pos σ)).mp h₂).trans
      (mul_le_mul_of_nonneg_left (width_mono ha) (zero_le_one.trans hH))
  have hB : 2*M ≤ H*X*canonicalWidth α := by
    rw [mul_right_comm H]
    exact mul_le_mul ha' (by unfold X;linarith) (by linarith) (by linarith)
  refine ⟨n,hw,?_,hB,⟨hx.trans hQ,hC,hp,le_add_of_le_of_nonneg hu (Nat.cast_nonneg (α:=ℝ) n),hd,hd',?_,?_,?_,h₃.trans hx'⟩⟩
  · rcases h' with rfl|hm
    · rw [cut_zero]
      exact (show d ≤ 2*M by linarith).trans hB
    exact hm.trans (le_mul_of_one_le_left (canonicalWidth_pos _).le (hx.trans hQ))
  · exact le_trans (show log (1/d) ≤ X by unfold X;linarith) hQ
  · exact le_trans (show M ≤ X by unfold X;linarith) hQ
  have hw' := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hx)
  have hy := le_mul_of_one_le_right (canonicalWidth_pos τ).le hx
  change _ ≤ H*X
  unfold X at hw' hy ⊢
  linarith only [hn,hM,hw',hy]

end
end KPZ.Modulus
