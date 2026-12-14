module

public import KPZ.Separation.Jump
public import KPZ.Road.Floor

@[expose] public section

namespace KPZ.Separation

open Real Filter Topology Road
noncomputable section

variable {s K C : ℝ} {M L Λ₀ : ℕ}

theorem choose_discount (hK : 200 ≤ K) (hL : 2 ≤ L) (hC : (L:ℝ) ≤ C) :
    ∃ (m : ℕ) (f : ℝ), 8*K*C ≤ 4^m ∧ 0 < f ∧ f < 1 ∧ f*(4*K)^m < 1 ∧
      K*(K*C/L)*f ≤ 1 := by
  have hk : 0 < K := by linarith
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hc := hl.trans_le hC
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (8*K*C) (by norm_num : (1:ℝ) < 4)
  obtain ⟨f,hf,hu⟩ := exists_between (by positivity :
    (0:ℝ) < min 1 (min (1/(4*K)^m) (1/(K*(K*C/L)))))
  obtain ⟨hu,hu'⟩ := lt_min_iff.mp hu
  obtain ⟨ht,hi⟩ := lt_min_iff.mp hu'
  rw [lt_div_iff₀ (by positivity)] at ht hi
  exact ⟨m,f,hm.le,hf,hu,ht,by rw [mul_comm]; exact hi.le⟩

theorem price_parameters (hs : Parameters s M)
    (hi : ∃ K : ℝ, 200 ≤ K ∧ ∀ᶠ Λ : ℕ in atTop, Improvement s M K Λ)
    (hp : TwoPeriods s M Λ₀) :
    ∀ R : ℝ, ∃ (a : PriceScales) (b C D : ℝ), a.s = s ∧ a.M = M ∧ R ≤ a.ratio ∧
      1 ≤ C ∧ 0 ≤ D ∧ PriceData a b C D := by
  intro R
  obtain ⟨b,U,hb,hu⟩ := price_floor hs
  obtain ⟨K,hK,hi⟩ := hi
  have hk : 0 < K := by linarith
  let δ := 1/(100*K)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ/100 < 1/4 := by
    rw [div_lt_iff₀ (by norm_num),show δ = 1/(100*K) from rfl,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨L,C,V,hL,hC,hr⟩ := price_rewidth hs (by positivity) hd'
  let C' := max C (R*L/K)
  have hC' : (L:ℝ) ≤ C' := hC.trans (le_max_left _ _)
  obtain ⟨m,f,hm,hf,hf',ht,hg⟩ := choose_discount hK hL hC'
  obtain ⟨H,h₁,h₂,h₃,h₄,h₅⟩ := ((eventually_ge_atTop (2*K)).and
    ((eventually_ge_atTop (10*M/δ)).and ((eventually_ge_atTop (2*(1000/s))).and
      ((eventually_ge_atTop (2*U)).and (eventually_ge_atTop (2*V)))))).exists
  rw [div_le_iff₀ hd,mul_comm H] at h₂
  let a : PriceScales := ⟨s,M,hs,K,hK,L,hL,C',hC',m,hm,f,hf,hf',ht,hg,H,
    by linarith,h₂,by linarith⟩
  have hf₀ : ∀ᶠ Λ : ℕ in atTop, ∀ n x, Admissible M n x → H/2 ≤ n*x →
      b ≤ price Λ s n x := by
    filter_upwards [hu] with Λ h n x ha hn
    exact h _ _ ha ((by linarith : U ≤ H/2).trans hn)
  have hr₀ : ∀ᶠ Λ : ℕ in atTop, Rewidth a Λ := by
    filter_upwards [eventually_gt_atTop 0] with Λ hΛ n x y hx hy hn h
    exact (hr _ hΛ _ _ _ hx hy ((by linarith : V ≤ H/2).trans hn) h).trans
      (mul_le_mul_of_nonneg_right (show C ≤ C' from le_max_left _ _) (price_nonneg hΛ _ _ _))
  obtain ⟨C₀,D,hC₀,hD,hd⟩ := controlled_prices (a := a) hb hf₀ hr₀ hi hp
  refine ⟨a,b,C₀,D,rfl,rfl,?_,hC₀,hD,hd⟩
  change R ≤ K*C'/L
  rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < L)),mul_comm K]
  exact (div_le_iff₀ hk).mp (le_max_right _ _)

/-- Theorem 8.1 given Propositions 8.3–8.4.
Only the improvement at factor 1/4 is needed. -/
theorem power_separation (hs : Parameters s M)
    (hi : ∃ K : ℝ, 200 ≤ K ∧ ∀ᶠ Λ : ℕ in atTop, Improvement s M K Λ)
    (hp : TwoPeriods s M Λ₀) :
    PowerSeparated := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hd⟩ := price_parameters hs hi hp 1
  exact power_of_data hd

end
end KPZ.Separation
