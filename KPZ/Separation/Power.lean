module

public import KPZ.Separation.Jump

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

def PriceFloor (s : ℝ) (M : ℕ) : Prop :=
  ∃ b K : ℝ, 0 < b ∧ ∀ᶠ Λ : ℕ in atTop, ∀ n w, Admissible M n w →
    K ≤ n*w → b ≤ price Λ s n w

def ChangeWidth (s : ℝ) (M : ℕ) : Prop :=
  ∀ h : ℝ, 0 < h → h < 1/4 → ∃ L : ℕ, ∃ C K : ℝ, 2 ≤ L ∧ (L:ℝ) ≤ C ∧
    ∀ Λ : ℕ, 0 < Λ → ∀ n w u, Admissible M n w → Admissible M (L*n) u →
      K ≤ n*w → (w/2 ≤ u ∧ u ≤ (1-h)*w ∨ u = w) →
      price Λ s (L*n) u ≤ C*price Λ s n w

/-- Theorem 8.1 given the price floor, the width comparison and Propositions 8.3–8.4.
Only the improvement at factor 1/4 is needed. -/
theorem power_separation (hs : Parameters s M)
    (hf : PriceFloor s M) (hr : ChangeWidth s M)
    (hi : ∃ K : ℝ, 200 ≤ K ∧ ∀ᶠ Λ : ℕ in atTop, Improvement s M K Λ)
    (hp : TwoPeriods s M Λ₀) :
    PowerSeparated := by
  obtain ⟨b,U,hb,hu⟩ := hf
  obtain ⟨K,hK,hi⟩ := hi
  have hk : 0 < K := by linarith
  let δ := 1/(100*K)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ/100 < 1/4 := by
    rw [div_lt_iff₀ (by norm_num),show δ = 1/(100*K) from rfl,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨L,C,V,hL,hC,hr⟩ := hr (δ/100) (by positivity) hd'
  obtain ⟨m,f,hm,hf,hf',ht,hg⟩ := choose_discount hK hL hC
  obtain ⟨H,h₁,h₂,h₃,h₄,h₅⟩ := ((eventually_ge_atTop (2*K)).and
    ((eventually_ge_atTop (10*M/δ)).and ((eventually_ge_atTop (2*(1000/s))).and
      ((eventually_ge_atTop (2*U)).and (eventually_ge_atTop (2*V)))))).exists
  rw [div_le_iff₀ hd,mul_comm H] at h₂
  let a : PriceScales := ⟨s,M,hs,K,hK,L,hL,C,hC,m,hm,f,hf,hf',ht,hg,H,
    by linarith,h₂,by linarith⟩
  apply power_of_comparisons (a := a) hb _ _ hi hp
  · filter_upwards [hu] with Λ h n x ha hn
    exact h _ _ ha ((by linarith : U ≤ H/2).trans hn)
  filter_upwards [eventually_gt_atTop 0] with Λ hΛ n x y hx hy hn h
  exact hr _ hΛ _ _ _ hx hy ((by linarith : V ≤ H/2).trans hn) h

end
end KPZ.Separation
