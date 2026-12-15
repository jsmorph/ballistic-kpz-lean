module

public import KPZ.RoadLower.Confined

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

open ProbabilityTheory
variable {ω η : Inputs}

variable {S U : Finset Point} {A B' : Set Inputs}

variable {Y : ℤ → ℤ}


variable {K L M : ℝ}

theorem subcharge (ha : 0 < a) (hp : Paid D ω.1 X 0 n) (hx : X 0 = 0)
    (hy : X n = y) (ht : travel Λ ω.1 X 0 n ≤ b)
    (h₀ : ω ∉ Excess Λ n D (1/a) M {0} Set.univ)
    (h₁ : ω ∉ Excess Λ n D (1/a) M Set.univ {y}) :
    ω ∈ BoundedLeg Λ D 0 n 0 y b (b+2*M*a) := by
  refine ⟨X,hp,hx,by simpa using hy,ht,?_⟩
  intro i j hij hj
  have h₂ := paid_weight (h := 0) (Nat.zero_le i) (hij.trans hj)
    (hp.part (by omega) (by omega)) (by simp [hx] : X (0+↑(0:ℕ)) ∈ ({0} : Set ℤ))
    (Set.mem_univ _) Λ (1/a)
  have h₃ := paid_weight (h := 0) hj le_rfl (hp.part (by omega) (by omega))
    (Set.mem_univ _) (by simp [hy] : X (0+n) ∈ ({y} : Set ℤ)) Λ (1/a)
  have aux {q : ℝ} (h : factor (-(1/a*q)) < factor M) : -(M*a) ≤ q := by
    have := factor_lt h
    rw [one_div,inv_mul_eq_div,← neg_div,div_lt_iff₀ ha] at this
    linarith
  have h₄ := aux (h₂.trans_lt (lt_of_not_ge h₀))
  have h₅ := aux (h₃.trans_lt (lt_of_not_ge h₁))
  have he := segment_join Λ ω.1 X 0 (hij.trans hj)
  rw [segment_add _ _ _ _ hij hj] at he
  unfold segment at he ⊢
  linarith only [h₄,h₅,he,ht]

theorem hit_tail (hΛ : 0 < Λ) (hd : (n:ℝ)*D.card ≤ (Λ:ℝ)/2*p) :
    (inputs Λ).real {ω | (Λ:ℝ)/2 ≤ hits D 0 (n*Λ^10) ω} ≤ p := by
  have hi : Integrable (hits D 0 (n*Λ^10)) (inputs Λ) :=
    (show MemLp (hits D 0 (n*Λ^10)) 2 (inputs Λ) from
      memLp_finsetSum' _ fun p _ => occupied_lp Λ p).integrable (by norm_num)
  have hn : 0 ≤ᵐ[inputs Λ] hits D 0 (n*Λ^10) := by
    refine ae_of_all _ fun ω => ?_
    simp only [Pi.zero_apply,hits,Finset.sum_apply]
    apply Finset.sum_nonneg
    intro p _
    unfold occupied
    split <;> norm_num
  have h := mul_meas_ge_le_integral_of_nonneg hn hi ((Λ:ℝ)/2)
  rw [hits_mean,Nat.cast_mul,Nat.cast_pow] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Λ:ℝ)/2)
  linarith only [h,hd,mul_le_mul_of_nonneg_left (density_estimate hΛ).2
    (by positivity : (0:ℝ) ≤ n*(D.card:ℝ))]

theorem lattice_leg (hΛ : 0 < Λ) (hv : 0 ≤ Penalty.v Λ)
    (he : |speed-Penalty.v Λ| * n ≤ 1) (hy : y.natAbs ≤ n) (hr : y.natAbs ≤ R+1)
    (ha : a+1 ≤ (Λ:ℝ)/2) (hb : 0 < b)
    (hd : (n:ℝ)*(KPZ.window 0 (R+1)).card ≤ (Λ:ℝ)/2*(p/16))
    (hf : n*(2*R+1:ℝ)^2/(Λ:ℝ)^10 ≤ p/16)
    (h₁ : expectedWeight Λ (n*Λ^10) (KPZ.window 0 (R+1)) (1/b) {0} Set.univ ≤ factor C)
    (h₂ : expectedWeight Λ (n*Λ^10) (KPZ.window 0 (R+1)) (1/b) Set.univ {y} ≤ factor C)
    (hM : exp (C-M) ≤ p/16)
    (h : p/2 ≤ (historyLaw (KPZ.window 0 R) n).real {r | KPZ.Short.reaches 0 y (speed*n-a) r}) :
    p/4 ≤ (inputs Λ).real
      (BoundedLeg Λ (KPZ.window 0 (R+1)) 0 (n*Λ^10) 0 y (a+1) (a+1+2*M*b)) := by
  have h₃ := h.trans (refine_bridge hΛ n R y _)
  have hm : MeasurableSet {z : Block (n*Λ^10) | speed*n-a ≤ bridgeGain Λ z (R+1) y} :=
    measurableSet_le measurable_const (measurable_bridge Λ _ _ _)
  rw [← ((world_window Λ 0 _).comp (Road.bits_law Λ)).measureReal_preimage
    hm.nullMeasurableSet] at h₃
  let D := KPZ.window 0 (R+1)
  let E := BoundedLeg Λ D 0 (n*Λ^10) 0 y (a+1) (a+1+2*M*b)
  let F := {ω | (Λ:ℝ)/2 ≤ hits D 0 (n*Λ^10) ω}
  let G := Excess Λ (n*Λ^10) D (1/b) M {0} Set.univ
  let H := Excess Λ (n*Λ^10) D (1/b) M Set.univ {y}
  have hz : p/2 ≤ (inputs Λ).real E + ((inputs Λ).real F +
      ((inputs Λ).real G + (inputs Λ).real H)) + p/16 := by
    refine h₃.trans (add_le_add ?_ hf)
    apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add le_rfl
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    by_cases hF : ω ∈ F
    · exact Or.inr (Or.inl hF)
    by_cases hG : ω ∈ G
    · exact Or.inr (Or.inr (Or.inl hG))
    by_cases hH : ω ∈ H
    · exact Or.inr (Or.inr (Or.inr hH))
    obtain ⟨X,hX,hx,hx',ht⟩ := bridge_path hΛ hv he hy hr ha (lt_of_not_ge hF) hω
    exact Or.inl (subcharge hb hX hx hx' ht hG hH)
  linarith only [hz,hit_tail hΛ hd,excess_prob h₁ M,excess_prob h₂ M,hM]

theorem small_errors (hp : 0 < p) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ Λ R : ℕ, n^4 ≤ Λ → R ≤ n^2 →
      K*n+1 ≤ (Λ:ℝ)/2 ∧
      (n:ℝ)*(KPZ.window 0 (R+1)).card ≤ (Λ:ℝ)/2*(p/16) ∧
      n*(2*R+1:ℝ)^2/(Λ:ℝ)^10 ≤ p/16 := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (160/p),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2*(K+1))] with
    n hn hx hy Λ R hΛ hR
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hΛ' : (n:ℝ)^4 ≤ Λ := by exact_mod_cast hΛ
  have hp' := (div_le_iff₀ hp).mp hx
  have hnΛ : n ≤ Λ := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans hΛ
  have hΛ₁ : 1 ≤ (Λ:ℝ) := by exact_mod_cast hn.trans hnΛ
  refine ⟨?_,?_,?_⟩
  · linarith only [hΛ',hn',mul_le_mul_of_nonneg_right hy (zero_le_one.trans hn'),
      pow_le_pow_right₀ hn' (by decide : 2 ≤ 4)]
  · rw [window_card]
    push_cast
    have hR' : (R:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hR
    have he : 2*((R:ℝ)+1)+1 ≤ 5*(n:ℝ)^2 := by linarith only [hR',one_le_pow₀ hn' (n := 2)]
    linarith only [mul_le_mul_of_nonneg_left he (zero_le_one.trans hn'),
      mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ (n:ℝ)^3),
      mul_le_mul_of_nonneg_right hΛ' hp.le]
  refine (RoadUpper.multiple_error hn hnΛ hR).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hm : (n:ℝ) ≤ (Λ:ℝ)^3 :=
    (Nat.cast_le.mpr hnΛ).trans (le_self_pow₀ hΛ₁ (by decide : 3 ≠ 0))
  linarith only [hp',mul_le_mul_of_nonneg_right hm hp.le]

end
end KPZ.RoadLower
