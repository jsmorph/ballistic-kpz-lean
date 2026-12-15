module

public import KPZ.Barrier.Budget
public import KPZ.Barrier.Trips

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Real

variable {n m k L : ℕ} {Z : Zone} {D S : Box} {U : Set ℤ} {r s t e c p δ : ℝ}

def BigCost (D : Box) (ω : Sample n) (S U : Set ℤ) (s : ℝ) :=
  s < speed*n ∧ ¬Crossing D ω S U s

theorem crossing_tail_bound {τ : ℝ≥0}
    (hb : Bounds Z L e c (k*(2*r)) r) (hr : 2*speed ≤ r)
    (hS : S.Nonempty) (hs : S ⊆ Z.domain)
    (hp : p < 1) (hd : (grid τ n).real {ω | ¬(Uniform Z L e c ω ∧ Local Z ω)} ≤ δ)
    (hf : (grid τ n).real {ω | ¬Crossing Z.domain ω S U s} + δ ≤ p)
    (hsr : s ≤ r) (ht : speed*L+k*(2*r) ≤ t) :
    (grid τ n).real {ω | BigCost Z.domain ω S U t} ≤ p^k + δ/(1-p) + δ := by
  have hu : (grid τ n).real {ω | ¬Uniform Z L e c ω} ≤ δ := by
    apply le_trans _ hd
    exact measureReal_mono (fun _ hn hu => hn hu.1) (measure_ne_top _ _)
  have hh : (grid τ n).real {ω | ¬Success Z ω S U r} ≤ p := by
    apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add le_rfl hd).trans hf))
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [coherent_ae τ n] with ω hω hn
    by_contra he
    have h₀ : Crossing Z.domain ω S U s := by_contra fun h => he (.inl h)
    have h₁ : Uniform Z L e c ω ∧ Local Z ω := by_contra fun h => he (.inr h)
    exact hn ((h₀.success hω h₁.2).mono hsr)
  apply le_trans _ (bound_of_shape hb hr hS hs hp hu hh)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [coherent_ae τ n] with ω hω hn
  exact ⟨ht.trans_lt hn.1,fun h => hn.2 ((h.crossing hω).mono ht)⟩

def stripError (n m : ℕ) (D : Box) := ((n:ℝ)+1)^2 * D.card * exception m

theorem strip_tail_with (h : 0 < loss (1/4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ n k : ℕ, 1 ≤ k →
      (k:ℝ) ≤ (m:ℝ)^(0.24:ℝ) → ∀ (D S : Box) (U : Set ℤ) (l u : ℤ),
      D = Finset.Icc l u → l+↑(30*m:ℕ) ≤ u-↑(30*m:ℕ) → S.Nonempty → S ⊆ D →
      ∀ (τ : ℝ≥0) (δ : ℝ),
      (∀ (Z : Zone) (L : ℕ) (e c : ℝ), Z.domain = D →
        (grid 1 n).real {ω | ¬(Uniform Z L e c ω ∧ Local Z ω)} ≤ stripError n m D →
        (grid τ n).real {ω | ¬(Uniform Z L e c ω ∧ Local Z ω)} ≤ δ) →
      ∀ p r : ℝ, p < 1 → r ≤ 500000*m →
      (grid τ n).real {ω | ¬Crossing D ω S U r} + δ ≤ p →
      (grid τ n).real {ω | BigCost D ω S U (C*k*m)} ≤
        p^k + δ/(1-p) + δ := by
  obtain ⟨c,hc,hc',hp⟩ := uniform_prob h
  obtain ⟨A,hA⟩ := exists_nat_ge (max 10000 (400000000/c))
  obtain ⟨hA,hA'⟩ := max_le_iff.mp hA
  rw [div_le_iff₀ hc,mul_comm] at hA'
  have hA₁ : 10000 ≤ A := by exact_mod_cast hA
  refine ⟨speed*A+1000000,by have := speed_pos;positivity,?_⟩
  have hh := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.005)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hp,eventually_ge_atTop 10,hh.eventually_ge_atTop A] with
    m hp hm hAm n k hk hk' D S U l u hz hw hS hs τ δ hδ p r hp' hr hf
  obtain ⟨hl,a,b⟩ := budget D hc hc' hA₁ hA' hm hAm hk hk'
  apply crossing_tail_bound b _ hS hs hp' (hδ _ _ _ _ rfl
    (hp n _ _ l u hz hw hl a)) hf hr
  · simp only [Nat.cast_mul]
    exact le_of_eq (by ring)
  linarith only [speed_ten,a.large]

theorem strip_tail (h : 0 < loss (1/4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ n k : ℕ, 1 ≤ k →
      (k:ℝ) ≤ (m:ℝ)^(0.24:ℝ) → ∀ (D S : Box) (U : Set ℤ) (l u : ℤ),
      D = Finset.Icc l u → l+↑(30*m:ℕ) ≤ u-↑(30*m:ℕ) → S.Nonempty → S ⊆ D →
      ∀ p r : ℝ, p < 1 → r ≤ 500000*m →
      (grid 1 n).real {ω | ¬Crossing D ω S U r} + stripError n m D ≤ p →
      (grid 1 n).real {ω | BigCost D ω S U (C*k*m)} ≤
        p^k + stripError n m D/(1-p) + stripError n m D := by
  obtain ⟨C,hC,h⟩ := strip_tail_with h
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with m h n k hk hk' D S U l u hz hw hS hs
  exact h n k hk hk' D S U l u hz hw hS hs 1 (stripError n m D) fun _ _ _ _ _ h => h

end
end KPZ.Barrier
