module

public import KPZ.Separation.Scales

@[expose] public section

namespace KPZ.Separation

open Real Filter Topology Road
noncomputable section

variable {a : PriceScales} {Λ i n : ℕ} {w X : ℕ → ℝ} {N : ℕ → ℕ}

def PriceEstimate (a : PriceScales) (Λ n : ℕ) (w₀ ε : ℝ) : Prop :=
  ∀ x, Admissible a.M n x → w₀ ≤ x →
    price Λ a.s n x ≤ n*(1+a.s)*Penalty.deficit Λ x + ε*n

def minWidth (a : PriceScales) (i : ℕ) :=
  level a.f (i+1)*(199/200)/(speed+1)/2

theorem minWidth_pos (a : PriceScales) (i : ℕ) : 0 < minWidth a i := by
  have := level_pos a.factor (i+1)
  have := speed_pos
  unfold minWidth
  positivity

theorem minWidth_le (hw : Widths Λ a.f w) (i : ℕ) :
    minWidth a i ≤ w (i+1)/2 := by
  unfold minWidth
  exact div_le_div_of_nonneg_right (hw.lower (i+1)) (by norm_num)

theorem eligible_of_estimate (hw : Widths Λ a.f w) (hn : 0 < n) (ht : a.M ∣ n)
    (hg : a.H ≤ n*w (i+1)) (h : PriceEstimate a Λ n (minWidth a i) (level a.f (i+1))) :
    ∃ x, Eligible a Λ w i n x := by
  have hf : 10*a.M ≤ a.δ*w (i+1)*n := by
    rw [mul_assoc,mul_comm (w _)]
    exact a.fine.trans (mul_le_mul_of_nonneg_left hg a.spacing.pos.le)
  obtain ⟨x,ha,hb,_⟩ := rounded_band hw a.spacing a.params.mesh hn ht hf
  refine ⟨x,ha,hb,hg,?_⟩
  obtain ⟨hl,hu⟩ := hb.fits hw a.spacing
  have hm := h x ha (by linarith [minWidth_le hw i,hw.pos (i+1)])
  have hd := (deficit_mono hw.penalty ha.positive.le hu (hw.le_one _)).trans_eq (hw.value _)
  have h₁ : 1+a.s+1 ≤ a.ratio := by linarith [a.params.small,a.ratio_lower,a.large]
  have hs := a.params.positive
  have hp := level_pos a.factor (i+1)
  rw [PriceScales.rate]
  linarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (n:ℝ)*(1+a.s)),
    mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ level a.f (i+1)*n)]

theorem least_prices (hw : Widths Λ a.f w)
    (h : ∀ w₀ ε : ℝ, 0 < w₀ → 0 < ε → ∀ᶠ n : ℕ in atTop, PriceEstimate a Λ n w₀ ε) :
    ∃ N X, LeastPrices a Λ w N X := by
  classical
  have hex (i : ℕ) : ∃ n : ℕ, ∃ x, Eligible a Λ w i n x := by
    have ht : Tendsto (fun k : ℕ => k*a.M) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k a.params.mesh) tendsto_id
    have hn := (tendsto_natCast_atTop_atTop.comp ht).atTop_mul_const (hw.pos (i+1))
    obtain ⟨k,hk,h₁,h₂⟩ := ((ht.eventually (eventually_gt_atTop 0)).and
      ((hn.eventually (eventually_ge_atTop a.H)).and (ht.eventually
        (h _ _ (minWidth_pos a i) (level_pos a.factor (i+1)))))).exists
    exact ⟨k*a.M,eligible_of_estimate hw hk (dvd_mul_left _ _) h₁ h₂⟩
  let N := fun i => Nat.find (hex i)
  have hx (i) : ∃ x, Eligible a Λ w i (N i) x := Nat.find_spec (hex i)
  choose X hX using hx
  exact ⟨N,X,hw,hX,fun i _ x hi => Nat.find_min' (hex i) ⟨x,hi⟩⟩

theorem LeastPrices.positive (h : LeastPrices a Λ w N X) (i : ℕ) : 0 < budget a N i :=
  mul_pos (a.rate_pos _) (Nat.cast_pos.mpr (h.valid i).admissible.length)

theorem LeastPrices.budget_floor (h : LeastPrices a Λ w N X) {b : ℝ}
    (hb : ∀ n x, Admissible a.M n x → a.H/2 ≤ n*x → b ≤ price Λ a.s n x)
    (i : ℕ) : b ≤ budget a N i :=
  (hb _ _ (h.valid i).admissible ((h.valid i).size h.toWidths)).trans (h.valid i).bound


theorem time_rounding {M : ℕ} (hm : 0 < M) {t : ℝ} (ht : M ≤ t) :
    ∃ n : ℕ, M ∣ n ∧ t ≤ n ∧ (n:ℝ) ≤ 2*t := by
  have hp : (0:ℝ) < M := by exact_mod_cast hm
  have hn : 0 ≤ t/M := div_nonneg (hp.le.trans ht) hp.le
  refine ⟨⌈t/M⌉₊*M,dvd_mul_left _ _,?_,?_⟩
  · rw [Nat.cast_mul]
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hn).le hp.le).trans
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul]
  linarith

theorem initial_budget (a : PriceScales) (h : ∀ᶠ Λ : ℕ in atTop, ∀ n : ℕ,
    (log Λ)^2 ≤ (n:ℝ) → (n:ℝ) ≤ 2*(log Λ)^2 →
      PriceEstimate a Λ n (minWidth a 0) (level a.f 1)) :
    ∀ᶠ Λ : ℕ in atTop, ∀ w N X, LeastPrices a Λ w N X →
      budget a N 0 ≤ (2*a.rate 0)*(1+log Λ)^2 := by
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp ht).atTop_mul_const (minWidth_pos a 0)
  filter_upwards [h,ht.eventually (eventually_ge_atTop (a.M:ℝ)),
    hg.eventually (eventually_ge_atTop a.H)] with Λ hΛ hl he w N X hN
  have hm : (1:ℝ) ≤ a.M := by exact_mod_cast a.params.mesh
  have h₀ : (a.M:ℝ) ≤ log Λ := hl
  have hl' : (a.M:ℝ) ≤ (log Λ)^2 := h₀.trans (le_self_pow₀ (hm.trans h₀) (by decide))
  obtain ⟨n,hd,hn,hu⟩ := time_rounding a.params.mesh hl'
  have hp : 0 < n := Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    ((hm.trans hl').trans hn))
  have hh : a.H ≤ (log Λ)^2 * minWidth a 0 := he
  have hx := minWidth_le hN.toWidths 0
  have hb : a.H ≤ n*w (0+1) :=
    hh.trans (mul_le_mul hn (by linarith [hN.pos 1]) (minWidth_pos a 0).le (by positivity))
  obtain ⟨x,hx⟩ := eligible_of_estimate hN.toWidths hp hd hb (hΛ n hn hu)
  have hj := (Nat.cast_le (α := ℝ)).mpr (hN.least _ _ _ hx)
  have hu' : (n:ℝ) ≤ 2*(1+log Λ)^2 := by nlinarith
  unfold budget
  linarith [mul_le_mul_of_nonneg_left (hj.trans hu') (a.rate_pos 0).le]

end
end KPZ.Separation
