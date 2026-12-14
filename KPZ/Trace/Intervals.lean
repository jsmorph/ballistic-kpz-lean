module

public import KPZ.Trace.Conditions
public import KPZ.Panels.Cover
public import KPZ.Panels.Paths

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Filter Set Penalty Road Junction Hull Panels
open scoped NNReal Classical
noncomputable section

variable {f : Filter ℕ} {C : ℕ → Setup} {X : ℕ → Inputs → ℤ → ℤ}
  {Z : ℕ → Point → Inputs → ℝ} {W : ℕ → ℝ} {D d T N K P : ℕ} {b M ε η U : ℝ}

def displacement (c : Setup) (x : ℤ → ℤ) (T i : ℕ) :=
  |(atRow c x ((i+1)*T):ℝ)-atRow c x (i*T)|

def slow (c : Setup) (x : ℤ → ℤ) (b : ℝ) (N T : ℕ) :=
  (Finset.range (N/T)).filter fun i => displacement c x T i ≤ b*T

theorem movement_floor (c : Setup) (x : ℤ → ℤ) (b : ℝ) (N : ℕ) (hT : 0 < T) (hb : 0 ≤ b) :
    b*(N:ℝ)-b*T-b*((slow c x b N T).card*T) ≤ movement c x N T := by
  let u := slow c x b N T
  have hu : u ⊆ Finset.range (N/T) := Finset.filter_subset _ _
  have hn : N < (N/T)*T+T := by
    rw [mul_comm]
    have := Nat.div_add_mod N T
    have := Nat.mod_lt N hT
    omega
  have hs (i) (hi : i ∈ Finset.range (N/T) \ u) : b*T ≤ displacement c x T i := by
    have hx := Finset.mem_sdiff.mp hi
    exact le_of_not_ge fun h => hx.2 (Finset.mem_filter.mpr ⟨hx.1,h⟩)
  have he := (Finset.sum_le_sum hs).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ =>
      show 0 ≤ displacement c x T i from abs_nonneg _)
  rw [Finset.sum_const,Finset.card_sdiff_of_subset hu,Finset.card_range,nsmul_eq_mul,
    Nat.cast_sub (by simpa using Finset.card_le_card hu)] at he
  change _ ≤ movement c x N T at he
  have hr : (N:ℝ) ≤ (↑(N/T):ℝ)*T+T := by exact_mod_cast hn.le
  change _-b*((u.card:ℝ)*T) ≤ _
  linarith only [he,mul_le_mul_of_nonneg_left hr hb]

theorem movement_large (hb : 0 < b) (he : 0 < ε) (hT : 0 < T) :
    ∀ᶠ N : ℕ in atTop, ∀ (c : Setup) (x : ℤ → ℤ),
      ((slow c x b N T).card:ℝ)*T ≤ ε/(2*b)*N →
      (b-ε)*N ≤ movement c x N T := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < ε/2 by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (b*T))] with N hN c x h
  have heq : b*(ε/(2*b)*N) = ε/2*N := by field_simp
  change b*T ≤ ε/2*N at hN
  linarith only [movement_floor c x b N hT hb.le,mul_le_mul_of_nonneg_left h hb.le,hN,heq]

def NoSlow (f : Filter ℕ) (C : ℕ → Setup) (P : ℕ) (X : ℕ → Inputs → ℤ → ℤ)
    (Z : ℕ → Point → Inputs → ℝ) (W : ℕ → ℝ) :=
  ∀ K : ℕ, 0 < K → ∀ b : ℝ, 0 < b → (∃ x ∈ attainable f C P, b < |x.1|) →
    ∀ U > (0:ℝ), ∀ ε > (0:ℝ), ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∃ A : ℕ,
      ∀ᶠ n in f, ∀ r : ℕ, 0 < r → A ≤ r → (r:ℝ) ≤ U*W n →
        Frequent (inputs (C n).Λ) (Z n) δ r →
        ∀ᶠ N : ℕ in atTop, (inputs (C n).Λ).real
          {ω | ε*N < (↑(slow (C n) (X n ω) b N (K*r)).card:ℝ)*(K*r:ℕ)} ≤ η

theorem NoSlow.movement (h : NoSlow f C P X Z W) (hK : 0 < K) (hb : 0 < b)
    (hx : ∃ x ∈ attainable f C P, b < |x.1|) (hu : 0 < U) (he : 0 < ε) (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∃ A : ℕ, ∀ᶠ n in f, ∀ r : ℕ, 0 < r → A ≤ r → (r:ℝ) ≤ U*W n →
      Frequent (inputs (C n).Λ) (Z n) δ r →
      ∀ᶠ N : ℕ in atTop, (inputs (C n).Λ).real
        {ω | Panels.movement (C n) (X n ω) N (K*r) < (b-ε)*N} ≤ η := by
  obtain ⟨δ,hd,A,ha⟩ := h K hK b hb hx U hu (ε/(2*b)) (by positivity) η hη
  refine ⟨δ,hd,A,?_⟩
  filter_upwards [ha] with n hn r hr hr' hw hf
  filter_upwards [hn r hr hr' hw hf,movement_large hb he (Nat.mul_pos hK hr)] with N hN hm
  refine (measureReal_mono ?_).trans hN
  intro ω hω
  exact lt_of_not_ge fun h => (not_lt.mpr (hm _ _ h)) hω

end
end KPZ.Trace
