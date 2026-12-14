module

public import KPZ.Separation.Recovery
public import KPZ.Road.Fixed
public import KPZ.Road.Varying

@[expose] public section

namespace KPZ.Separation

open Real Filter Topology Road
noncomputable section

variable {a : PriceScales} {Λ Λ₀ T i j : ℕ} {w X : ℕ → ℝ} {N : ℕ → ℕ}

theorem LeastPrices.enlarge (h : LeastPrices a Λ w N X) (i T : ℕ) {B : ℝ}
    (hb : budget a N i ≤ B) :
    ∃ n : ℕ, Admissible a.M n (X i) ∧ price Λ a.s n (X i) ≤ a.rate i * n ∧
      B ≤ a.rate i * n ∧ a.f * (a.rate i * n) ≤ 2*((T:ℝ)+1)*B ∧
      (T:ℝ) ≤ n*X i ∧ a.H ≤ n*w (i+2) := by
  have hp := (h.positive i).trans_le hb
  have ht : 1 ≤ (T:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) T]
  have hr : B ≤ ((T:ℝ)+1)*B / a.f := by
    rw [le_div_iff₀ a.factor]
    exact (mul_le_of_le_one_right hp.le a.small.le).trans (le_mul_of_one_le_left hp.le ht)
  obtain ⟨n,hn,hc,hl,hu⟩ := h.group i (hb.trans hr)
  refine ⟨n,hn,hc,hr.trans hl,?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ a.factor] at hu
    linarith
  rw [div_le_iff₀ a.factor] at hl
  have he : ((T:ℝ)+1)*N i ≤ a.f*n := by
    apply le_of_mul_le_mul_left _ (a.rate_pos i)
    have hi := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ T+1)
    unfold budget at hi
    linarith
  have ht' : N i ≤ a.f*n := (le_mul_of_one_le_left (Nat.cast_nonneg _) ht).trans he
  have hg : 1 ≤ N i * X i := (by linarith [a.size,a.large] : 1 ≤ a.H/2).trans
    ((h.valid i).size h.toWidths)
  have hs := he.trans (mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) a.small.le)
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right hs (h.valid i).admissible.positive.le
    linarith [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) T)]
  apply (h.valid i).large.trans
  apply (mul_le_mul_of_nonneg_right ht' (h.pos _).le).trans
  rw [mul_comm a.f,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.ratio _) (Nat.cast_nonneg n)

def UniformRecovery (a : PriceScales) (Λ₀ T : ℕ) : Prop :=
  ∀ p : PeriodPair, Comparable a.s a.M Λ₀ a.bounds p →
    T ≤ p.n*p.w → T*p.n ≤ (p.n':ℝ) → T*(p.n*p.w) ≤ p.n'*p.w' →
    ∃ m : ℕ, 0 < m ∧ m ≤ T ∧ Recovered a.s a.M a.bounds.D a.error p m

def jumpFactor (T : ℕ) := 2*((T:ℝ)+1)^2

theorem jumpFactor_ge (T : ℕ) : 1 ≤ jumpFactor T := by
  unfold jumpFactor
  nlinarith [Nat.cast_nonneg (α := ℝ) T]

theorem LeastPrices.jump (h : LeastPrices a Λ w N X) (hl : Λ₀ ≤ Λ)
    (hr : UniformRecovery a Λ₀ T) (i j : ℕ) (he : ¬ Sharp a.δ w i) (hij : i < j)
    (hs : duration T ≤ count (Sharp a.δ w) j - count (Sharp a.δ w) i) :
    budget a N (i+1) ≤ jumpFactor T * max (budget a N i) (budget a N j) := by
  let B := max (budget a N i) (budget a N j)
  obtain ⟨n,hn,hp,hb,hu,ht,hg⟩ := h.enlarge i T (B := B) (le_max_left _ _)
  obtain ⟨k,hk,hp',hb',hu'⟩ := h.group j ((le_max_right _ _).trans hb)
  obtain ⟨ht₁,ht₂⟩ := h.later hij.le hs hb'
  have hc := h.comparable hl hij.le he hn hk hp (hp'.trans hu')
  obtain ⟨m,hm,hm',hm''⟩ := hr _ hc ht ht₁ ht₂
  apply (h.recover hm hg hm'').trans
  have h₁ : (m:ℝ) ≤ T+1 := (Nat.cast_le.mpr hm').trans (le_add_of_nonneg_right zero_le_one)
  have h₂ := mul_le_mul h₁ hu (mul_nonneg a.factor.le
    (mul_nonneg (a.rate_pos i).le (Nat.cast_nonneg _))) (by positivity)
  unfold B at h₂
  unfold jumpFactor
  linarith only [h₂]

def PriceData (a : PriceScales) (b C D : ℝ) : Prop :=
  ∀ᶠ Λ : ℕ in atTop, ∃ w N X, LeastPrices a Λ w N X ∧
    PriceControl (Sharp a.δ w) (budget a N) b C D

theorem controlled_prices {b : ℝ} (hb : 0 < b)
    (hf : ∀ᶠ Λ : ℕ in atTop,
      ∀ n x, Admissible a.M n x → a.H/2 ≤ n*x → b ≤ price Λ a.s n x)
    (hr : ∀ᶠ Λ : ℕ in atTop, Rewidth a Λ)
    (hi : ∀ᶠ Λ : ℕ in atTop, Improvement a.s a.M a.K Λ)
    (hp : TwoPeriods a.s a.M Λ₀) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 ≤ D ∧ PriceData a b C D := by
  obtain ⟨T,ht⟩ := hp.uniform a.bounds a.error_pos
  refine ⟨jumpFactor T,duration T,jumpFactor_ge T,duration_nonneg T,?_⟩
  filter_upwards [hf,hr,hi,widths_exist a.factor a.small,eventually_ge_atTop Λ₀]
    with Λ hf' hr' hi' hw hΛ
  obtain ⟨w,hw⟩ := hw
  obtain ⟨N,X,h⟩ := least_prices (a := a) hw
    (fun _ _ hx he => price_fixed hw.penalty a.params hx he)
  exact ⟨w,N,X,h,hb,jumpFactor_ge T,duration_nonneg T,h.budget_floor hf',
    h.drop hi' hr',h.jump hΛ ht⟩

theorem power_of_data {b C D : ℝ} (hd : PriceData a b C D) : PowerSeparated := by
  apply power_of_prices (C := C) (D := D) (b := b)
    a.spacing.pos a.factor a.small (level_pos a.factor 1)
    (mul_pos (by norm_num : (0:ℝ) < 2) (a.rate_pos 0))
  have hv := initial_budget a (by
    filter_upwards [price_varying a.params (minWidth_pos a 0) (level_pos a.factor 1)]
      with Λ h n hn hn' x hx he
    exact h n x hx he hn hn')
  filter_upwards [hd,hv] with Λ h hv'
  obtain ⟨w,N,X,h,hp⟩ := h
  refine ⟨w,budget a N,⟨hp,h.pos,h.anti,h.upper 0,?_⟩,hv' _ _ _ h⟩
  intro i
  rw [h.value,level,level,pow_succ,pow_one]
  ring

theorem power_of_comparisons {b : ℝ} (hb : 0 < b)
    (hf : ∀ᶠ Λ : ℕ in atTop,
      ∀ n x, Admissible a.M n x → a.H/2 ≤ n*x → b ≤ price Λ a.s n x)
    (hr : ∀ᶠ Λ : ℕ in atTop, Rewidth a Λ)
    (hi : ∀ᶠ Λ : ℕ in atTop, Improvement a.s a.M a.K Λ)
    (hp : TwoPeriods a.s a.M Λ₀) :
    PowerSeparated := by
  obtain ⟨_,_,_,_,hd⟩ := controlled_prices hb hf hr hi hp
  exact power_of_data hd

end
end KPZ.Separation
