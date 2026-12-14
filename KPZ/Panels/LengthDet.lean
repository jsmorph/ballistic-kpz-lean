module

public import KPZ.Panels.Peak

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

variable {J P N n : ℕ} {c : Setup} {X : ℤ → ℤ} {ω : Inputs} {κ L Z : ℝ}

theorem shift_sum (g : ℕ → ℝ) (n k : ℕ) :
    ∑ i ∈ Finset.range n, (g (i+k)-g i) =
      ∑ j ∈ Finset.range k, (g (n+j)-g j) := by
  have h := Finset.sum_range_add g k n
  rw [add_comm k n,Finset.sum_range_add] at h
  simp only [Finset.sum_sub_distrib,add_comm k] at h ⊢
  linarith

theorem shift_le (g : ℕ → ℝ) (n k : ℕ) {D : ℝ}
    (h : ∀ i < k, g (n+i)-g i ≤ D) :
    ∑ i ∈ Finset.range n, (g (i+k)-g i) ≤ k*D := by
  rw [shift_sum]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun i hi => h i (Finset.mem_range.mp hi))).trans_eq
    (by rw [Finset.card_range,nsmul_eq_mul])

theorem middle_sum (g : ℕ → ℝ) (n k m : ℕ) {D : ℝ} (h : ∀ i, g i ≤ D) :
    ∑ i ∈ Finset.range (n+k+m), g i ≤ ∑ i ∈ Finset.range n, g (i+k) + (k+m:ℝ)*D := by
  have h₁ := Finset.sum_le_card_nsmul (Finset.range k) g D (fun i _ => h i)
  have h₂ := Finset.sum_le_card_nsmul (Finset.range m) (fun i => g (n+k+i)) D (fun i _ => h _)
  rw [Finset.card_range,nsmul_eq_mul] at h₁ h₂
  rw [Finset.sum_range_add,add_comm n k,Finset.sum_range_add]
  simp only [add_comm k] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem variation_middle (hX : steps X) (c : Setup) (hn : N = n+widthAt J) :
    (variation c X N:ℝ) ≤
      ∑ i ∈ Finset.range n, (peak c X (i+shiftBy J):ℝ) + (widthAt J:ℝ)*c.f.layers + N := by
  have hw : shiftBy J ≤ widthAt J := by unfold widthAt; omega
  have hg := middle_sum (fun i => (peak c X i:ℝ)) n (shiftBy J) (widthAt J-shiftBy J)
    (D := c.f.layers) (fun i => by exact_mod_cast peak_le hX c i)
  rw [show n+shiftBy J+(widthAt J-shiftBy J) = N by omega,Nat.cast_sub hw,
    add_sub_cancel] at hg
  rw [variation_eq,Nat.cast_add,Nat.cast_sum]
  exact add_le_add hg le_rfl

theorem anchor_debit (hX : steps X) (hL : payment c X N ω ≤ L*N)
    (hn : N = n+widthAt J) {A : ℕ → Marked} (hA : Anchored c J P ω X N A)
    {D : ℝ} (hd : 0 ≤ D)
    (hD : ∀ X P ω N a, steps X → Active c P ω X N a →
      |debit c X ω a| ≤ D*(index c a+1) ∧
      |payment c X N ω-debit c X ω a| ≤ D*((N:ℝ)+1-index c a)) :
    ∑ i ∈ Finset.range n, (debit c X ω (A (i+2*shiftBy J))-debit c X ω (A i)) ≤
      (2*shiftBy J:ℝ) * (|L| * N + 2*D*(widthAt J+1)) := by
  have hx : ∀ i < 2*shiftBy J,
      debit c X ω (A (n+i))-debit c X ω (A i) ≤ |L| * N + 2*D*(widthAt J+1) := by
    intro i hi
    have hw : 2*shiftBy J+2*J+1 = widthAt J := rfl
    obtain ⟨ha,_,ha'⟩ := hA i (by omega)
    obtain ⟨hb,hb',_⟩ := hA (n+i) (by omega)
    have h₁ := (abs_le.mp (hD _ _ _ _ _ hX ha).1).1
    have h₂ := (abs_le.mp (hD _ _ _ _ _ hX hb).2).1
    have h₃ : (index c (A i):ℝ) ≤ widthAt J := by
      exact_mod_cast (show index c (A i) ≤ widthAt J by omega)
    have h₄ : (N:ℝ) ≤ widthAt J+index c (A (n+i)) := by
      exact_mod_cast (show N ≤ widthAt J+index c (A (n+i)) by omega)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hd,mul_le_mul_of_nonneg_left h₄ hd,
      hL,mul_le_mul_of_nonneg_right (le_abs_self L) (Nat.cast_nonneg (α := ℝ) N)]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    shift_le (fun i => debit c X ω (A i)) n (2*shiftBy J) hx

theorem shift_budget {F : ℕ → ℝ} (hm : Monotone F) (h₀ : F 0 = 0) (h₁ : F (N+1) ≤ Z)
    {k : ℕ} (h : n+k ≤ N+1) :
    ∑ i ∈ Finset.range n, (F (i+k)-F i) ≤ k*Z := by
  apply shift_le
  intro i hi
  exact sub_le_self _ (h₀.ge.trans (hm (Nat.zero_le i))) |>.trans
    ((hm (show n+i ≤ N+1 by omega)).trans h₁)

def baseRate (J : ℕ) (κ L : ℝ) := κ+4*κ*J+2*shiftBy J*|L|+1

def extraRate (J : ℕ) : ℝ := 3*widthAt J

theorem extraRate_nonneg (J : ℕ) : 0 ≤ extraRate J := by unfold extraRate; positivity

theorem length_det (c : Setup) (hs : Spacing J P) (hκ : 0 ≤ κ) (L : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (ω : Inputs) (X : ℤ → ℤ) (Z : ℝ),
      steps X → payment c X N ω ≤ L*N → Budget c P ω X N κ 0 Z →
      κ*variation c X N ≤ baseRate J κ L*N + extraRate J*Z := by
  obtain ⟨D,hd,hD⟩ := debit_boundary c
  let E : ℝ := κ*widthAt J*c.f.layers + 2*shiftBy J*(2*D*(widthAt J+1))
  filter_upwards [eventually_ge_atTop (widthAt J),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop E)] with N hn he
  intro ω X Z hx hL hb
  obtain ⟨F,hm,h₀,h₁,h⟩ := hb
  let n := N-widthAt J
  have hn' : N = n+widthAt J := (Nat.sub_add_cancel hn).symm
  have hnc : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
  obtain ⟨A,hA⟩ := anchors hs ω hx N c
  have ha := anchor_debit hx hL hn' hA hd hD
  have hf := shift_budget hm h₀ h₁ (n := n) (k := widthAt J) (by omega)
  have hp := Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => peak_shift hs hx hκ hA h hm (i := i)
      (by have := Finset.mem_range.mp hi; omega))
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range,
    ← Finset.mul_sum] at hp
  have hv := mul_le_mul_of_nonneg_left (variation_middle hx c hn') hκ
  have hc := mul_le_mul_of_nonneg_left hnc (show 0 ≤ 4*κ*J by positivity)
  unfold baseRate extraRate
  unfold E at he
  linarith only [ha,hf,hp,hv,hc,he]

end
end KPZ.Panels
