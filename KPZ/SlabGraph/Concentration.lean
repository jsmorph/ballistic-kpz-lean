module

public import KPZ.SlabGraph.Separation

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open MarkedRows Resample
variable {X : Type*} {Y : (Fin n → X) → Table n} {F : (Fin n → X) → ℝ}

open Response
variable [MeasurableSpace X] {μ : Fin n → Measure X} [∀ i, IsProbabilityMeasure (μ i)]

variable (h : Prices q ε C Y F) (hC : 1 ≤ C) (hK : 1 ≤ K) (hq : 8 ≤ q) (hn : 1 ≤ n)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hf : Measurable F) (hc : Controlled μ Y q K)

private theorem root (hu : 0 < u) :
    √(size n q u) ≤ √n + u^(q-1) := by
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [size,show 2*q-2 = (q-1)*(2:ℝ) by ring,rpow_mul hu.le,Real.rpow_two,
    add_sq,sq_sqrt (by positivity)]
  linarith [show 0 ≤ 2*√(n:ℝ)*u^(q-1) by positivity]

include h hC hK hq hn he he' hf hc in
private theorem prices_tail :
    ∃ m : ℝ, (∀ u : ℝ, 1 ≤ u → (Measure.pi μ).real
      {ω | (1500*C*K*√n)*u^(q-1) < |F ω-m|} ≤ 98*exp (-u)) ∧
      ∀ u : ℝ, 1 ≤ u → (Measure.pi μ).real
        {ω | (160*ε*C*K*√n)*u^(2*q-2) < |F ω-m|} ≤ 98*exp (-u) := by
  obtain ⟨m,hm,ht⟩ := h.median hC hK hq hn he he' hf hc
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ √(n:ℝ) := by simpa using sqrt_le_sqrt hn'
  have ha : 0 ≤ C*K := by positivity
  refine ⟨m,fun u hu => ?_,fun u hu => ?_⟩
  · rcases le_or_gt (u^(q-1)) (√(n:ℝ)) with hu'|hu'
    · apply le_trans _ (ht u hu)
      apply measureReal_mono _ (measure_ne_top _ _)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      apply lt_of_le_of_lt _ hω
      have hh : √(size n q u) ≤ 2*√(n:ℝ) := by
        linarith only [root (n:=n) (q:=q) (zero_lt_one.trans_le hu),hu']
      apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
      have hh' : 0 ≤ C*K*√(n:ℝ)*u^(q-1) := by positivity
      linarith only [hh',mul_le_mul_of_nonneg_right he' hh']
    · apply le_trans _ ((h.crude hC hn hc hu).trans
        (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 98) (exp_pos _).le))
      apply measureReal_mono _ (measure_ne_top _ _)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra! hl
      have h₁ : (n:ℝ) ≤ √(n:ℝ)*u^(q-1) :=
        (mul_self_sqrt (by positivity : (0:ℝ) ≤ n)).symm.le.trans
          (mul_le_mul_of_nonneg_left hu'.le (sqrt_nonneg _))
      have h₂ : u^4 ≤ √(n:ℝ)*u^(q-1) := by
        rw [← rpow_natCast]
        exact (rpow_le_rpow_of_exponent_le hu (by push_cast; linarith : ((4:ℕ):ℝ) ≤ q-1)).trans
          (le_mul_of_one_le_left (by positivity) hs)
      linarith only [abs_sub (F ω) m,hω,hl,hm,mul_le_mul_of_nonneg_left h₁ ha,
        mul_le_mul_of_nonneg_left h₂ ha,mul_nonneg ha (Nat.cast_nonneg n)]
  · apply le_trans _ (ht u hu)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    apply lt_of_le_of_lt _ hω
    have hu' := zero_lt_one.trans_le hu
    have h₁ : 1 ≤ u^(q-1) := one_le_rpow hu (by linarith)
    have h₂ : √(size n q u) ≤ 2*√(n:ℝ)*u^(q-1) := by
      linarith only [root (n:=n) (q:=q) hu',le_mul_of_one_le_right (sqrt_nonneg (n:ℝ)) h₁,
        le_mul_of_one_le_left (zero_le_one.trans h₁) hs]
    apply (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq
    rw [show 2*q-2 = (q-1)+(q-1) by ring,rpow_add hu']
    ring

def fluctuation (q C K : ℝ) := 3000*momentFactor (q-1) 98*C*K

def gain (q C K : ℝ) := 320*momentFactor (2*q-2) 98*C*K*2^(2*q-2)

theorem fluctuation_pos (hq : 8 ≤ q) (hC : 1 ≤ C) (hK : 1 ≤ K) : 0 < fluctuation q C K := by
  have := momentFactor_pos (by linarith : 1 ≤ q-1) (by norm_num : (0:ℝ)<98)
  unfold fluctuation
  positivity

theorem gain_pos (hq : 8 ≤ q) (hC : 1 ≤ C) (hK : 1 ≤ K) : 0 < gain q C K := by
  have := momentFactor_pos (by linarith : 1 ≤ 2*q-2) (by norm_num : (0:ℝ)<98)
  unfold gain
  positivity

include h hC hK hq hn he he' hf hc in
theorem Prices.moments :
    (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
      NormBound (Measure.pi μ) (fun ω => F ω - ∫ v, F v ∂Measure.pi μ) p
        (fluctuation q C K*p.toReal^(q-1)*√n)) ∧
    NormBound (Measure.pi μ) (fun ω => F ω - ∫ v, F v ∂Measure.pi μ) 2
      (gain q C K*ε*√n) := by
  obtain ⟨m,h₁,h₂⟩ := prices_tail h hC hK hq hn he he' hf hc
  have hf' : Measurable (fun ω => F ω-m) := hf.sub_const m
  constructor
  · intro p hp hp'
    have hh := norm_tail (by norm_num) (by linarith) (by positivity) hf' h₁ hp hp'
    apply (center hh hp hp').mono
    unfold fluctuation
    exact le_of_eq (by ring)
  have hh := norm_tail (by norm_num) (by linarith) (by positivity) hf' h₂
    (by norm_num : (1:ℝ≥0∞) ≤ 2) (by norm_num)
  apply (center hh (by norm_num) (by norm_num)).mono
  unfold gain
  rw [ENNReal.toReal_ofNat]
  exact le_of_eq (by ring)

end

end KPZ.SlabGraph
