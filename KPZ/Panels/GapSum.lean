module

public import KPZ.Panels.Gap

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

variable {c : Setup} {X : ℤ → ℤ} {J P N T : ℕ} {M κ L ε D Y Z : ℝ}
  {ω : Inputs} {A : ℕ → Marked} {F : ℕ → ℝ}

theorem shift_four (hF : Monotone F) (h₀ : F 0 = 0) (h₁ : F (N+1) ≤ Y)
    (ht : 0 < T) (hn : 4*T ≤ N) :
    ∑ i ∈ Finset.range (blocks N T), (F ((i+4)*T)-F (i*T)) ≤ 4*Y := by
  have h (i : ℕ) (hi : i < 4) : F ((blocks N T+i)*T)-F (i*T) ≤ Y := by
    have := blocks_trim ht hn
    have h₁' := (Nat.le_div_iff_mul_le ht).mp (show blocks N T+i ≤ N/T by omega)
    exact (sub_le_self _ (h₀.ge.trans (hF (Nat.zero_le _)))).trans
      ((hF (Nat.le_succ_of_le h₁')).trans h₁)
  simpa only [Nat.cast_ofNat] using shift_le (fun i => F (i*T)) (blocks N T) 4 h

theorem shift_debit (hX : steps X) (hL : payment c X N ω ≤ L*N)
    (hA : Anchored c J P ω X N A) (ht : 4*J < T) (hn : 4*T ≤ N)
    (hD : ∀ X P ω N a b (r : ℕ), steps X → Active c P ω X N a →
      Active c P ω X N b → index c a ≤ r → N ≤ index c b+r →
      |payment c X N ω-(debit c X ω b-debit c X ω a)| ≤ D*(r+1)) :
    ∑ i ∈ Finset.range (blocks N T),
      (debit c X ω (A ((i+3)*T))-debit c X ω (A (i*T))) ≤ 3*(|L| * N+D*(4*T+1)) := by
  have ht' : 0 < T := by omega
  let H i := debit c X ω (A (i*T))
  have h (i : ℕ) (hi : i < 3) : H (blocks N T+i)-H i ≤ |L| * N+D*(4*T+1) := by
    have hv := blocks_trim ht' hn
    have hi' : i*T ≤ 2*T := Nat.mul_le_mul_right _ (by omega)
    have hz : (blocks N T+i)*T+2*J < N := by
      rw [Nat.add_mul]
      have hu := Nat.div_mul_le_self N T
      rw [← hv,Nat.add_mul] at hu
      omega
    obtain ⟨ha,_,ha'⟩ := hA (i*T) (by omega)
    obtain ⟨hb,hb',_⟩ := hA _ hz
    have hr : N ≤ index c (A ((blocks N T+i)*T))+4*T := by
      have := Nat.add_mul (blocks N T) i T
      have := blocks_lower N ht'
      omega
    have he := (abs_le.mp (hD _ _ _ _ _ _ (4*T) hX ha hb (by omega) hr)).1
    push_cast at he
    unfold H
    linarith only [he,hL,mul_le_mul_of_nonneg_right (le_abs_self L)
      (Nat.cast_nonneg (α := ℝ) N)]
  simpa only [Nat.cast_ofNat] using shift_le H (blocks N T) 3 h

theorem gap_total (hs : Spacing J P) (hX : steps X)
    (hm : 0 ≤ M) (hk : 0 ≤ κ) (ht : 4*J < T) (hn : 4*T ≤ N)
    (hA : Anchored c J P ω X N A) (hw : DebitBound c P ω X N Y)
    (hb : LongBudget c P ω X N T κ (κ*M) Z) :
    κ*(∑ i ∈ Finset.range (blocks N T), blockGap c X M T i) ≤
      (∑ i ∈ Finset.range (blocks N T),
        (debit c X ω (A ((i+3)*T))-debit c X ω (A (i*T)))) +
      8*Y + 3*Z + blocks N T * (κ*(4*(1+M)*J)) := by
  obtain ⟨F,hF,h₀,h₁,hf⟩ := hw
  obtain ⟨G,hG,g₀,g₁,hg⟩ := hb
  have ht' : 0 < T := by omega
  have h (i) (hi : i ∈ Finset.range (blocks N T)) :
      κ*blockGap c X M T i ≤
        (debit c X ω (A ((i+3)*T))-debit c X ω (A (i*T))) +
        2*(F ((i+4)*T)-F (i*T)) + (G (i+3)-G i) + κ*(4*(1+M)*J) := by
    have hu := Finset.mem_range.mp hi
    have h₁ := blocks_end hu
    rw [Nat.add_mul] at h₁
    obtain ⟨hx,hx₁,hx₂⟩ := hA (i*T) (by omega)
    obtain ⟨hy,hy₁,hy₂⟩ := hA ((i+3)*T) (by rw [Nat.add_mul]; omega)
    obtain ⟨a,b,ha,hb,he,hl,hr,hd⟩ := gap_contacts hs ω hX hm ht hu c
    have h₂ := (index_lt hx ha (by omega)).le
    have h₃ := (index_lt hb hy (by omega)).le
    have h₄ := index_le c he
    have h₅ := hF hx₁
    have h₆ := hF (show i*T ≤ index c b by omega)
    have h₇ := hF (show index c a+1 ≤ (i+4)*T by
      rw [Nat.add_mul] at hr ⊢
      omega)
    have h₈ := hF (show index c (A ((i+3)*T))+1 ≤ (i+4)*T by
      have := Nat.add_mul i 3 T
      have := Nat.add_mul i 4 T
      omega)
    have h₉ := hg i hu a b ha hb he (by omega) hr
    linarith only [mul_le_mul_of_nonneg_left hd hk,h₉,hf _ _ hx ha h₂,hf _ _ hb hy h₃,
      h₅,h₆,h₇,h₈]
  have he := Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,← Finset.mul_sum] at he
  linarith only [he,time_shift hG g₀ g₁ ht' hn,shift_four hF h₀ h₁ ht' hn]

theorem gap_det (c : Setup) (hs : Spacing J P) (hm : 0 ≤ M) (hk : 0 ≤ κ)
    (hε : 0 < ε) (ht : 4*J < T) (ht' : 4*(1+M)*J ≤ ε*T) (L : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ ω X Y Z, steps X → payment c X N ω ≤ L*N →
      DebitBound c P ω X N Y → LongBudget c P ω X N T κ (κ*M) Z →
      κ*totalExcess c X M N T ≤ (3*|L|+1)*N + 8*Y + 3*Z + κ*ε*N := by
  obtain ⟨D,_,hD⟩ := endpoints c
  have hT : 0 < T := by omega
  filter_upwards [eventually_ge_atTop (4*T),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (3*D*(4*T+1) + κ*(4*T*c.f.layers)))] with N hn hd
  intro ω X Y Z hX hL hw hb
  obtain ⟨A,hA⟩ := anchors hs ω hX N c
  have h₁ := shift_debit (D := D) hX hL hA ht hn
    (fun X P ω N a b r hx ha hb hl hr => (hD X P ω N a b r hx ha hb hl hr).1)
  have h₂ := gap_total hs hX hm hk ht hn hA hw hb
  have h₃ := mul_le_mul_of_nonneg_left (middle_excess c hX hm hT hn) hk
  have h₄ : (blocks N T:ℝ)*T ≤ N := by exact_mod_cast blocks_bound N T
  have h₅ := mul_le_mul_of_nonneg_left ht'
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (blocks N T)) hk)
  have h₆ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg hk hε.le)
  linarith only [h₁,h₂,h₃,h₅,h₆,hd]

end
end KPZ.Panels
