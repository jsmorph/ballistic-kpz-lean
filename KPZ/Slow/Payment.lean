module

public import KPZ.Slow.Window

@[expose] public section

namespace KPZ.SlowIntervals

open MeasureTheory Set Filter Penalty Road Local Junction Tests Activation Trials Access
open scoped Classical
noncomputable section

variable {c : Setup} {J P T B t R r Q m N i : ℕ} {z x : Point} {ω : Inputs}
  {k : ℤ} {H p A v u L ε : ℝ} {Z : Finset Point} {S : Set Point} {G D : Inputs → ℝ}
variable {Y : Inputs → ℤ → ℤ} {start₀ a j d : ℕ} {F : ℕ → ℝ} {b δ : ℝ}

structure Parameters (J P T B t R r Q : ℕ) (b v H u A : ℝ) : Prop where
  spacing : Spacing J P
  near : 2*J ≤ B
  connects : margin 2 P ≤ B
  radius : nodeRadius P ≤ B
  duration : T = t+16*B
  long : 4*nodeRadius P < t
  aspect : T ≤ Q*B
  level : 0 < r
  slope : v ≤ R
  inside : b*T+B ≤ v*t
  positive : 0 < A
  price : A*T+2*H*B+r ≤ u*r

def owed (c : Setup) (P T B t R r Q : ℕ) (v u H A : ℝ) (Y : Inputs → ℤ → ℤ)
    (F : ℕ → ℝ) (ω : Inputs) (i : ℕ) :=
  1 - ind (missed c P T B t R r Q v u H (place c (Y ω) T B i)) ω - gain F T i/(A*T)

namespace Parameters

variable (h : Parameters J P T B t R r Q b v H u A)
include h

theorem bin_pos : 0 < B := by
  have hm := h.connects
  unfold margin at hm
  omega

theorem bin_le : B ≤ T := by rw [h.duration]; omega

theorem time_le : t ≤ T := by rw [h.duration]; omega

theorem time_pos : 0 < T := h.bin_pos.trans_le h.bin_le

theorem choice (hi : i ∈ Trace.slow c (Y ω) b N T) :
    offset c (Y ω) T B i ∈ choices B t R Q v :=
  slow_choice h.slope (h.time_le.trans h.aspect) h.bin_pos h.inside hi

theorem window_mean (W : Window c Y T B t R m a L) :
    (∫ ω, W.bill P r Q v u ω ∂inputs c.Λ) ≤ rate R Q L r*m :=
  W.bill_bound h.radius h.bin_le h.aspect h.time_le h.long h.slope h.level u

theorem window_sum (W : Window c Y T B t R m a L) :
    ∀ᵐ ω ∂inputs c.Λ, ∀ N F, Panels.steps (Y ω) → Monotone F →
      Controls c P N (Y ω) ω F → ∀ I ⊆ Trace.slow c (Y ω) b N T, I ⊆ Finset.Ico a (a+m) →
      ∑ i ∈ I, owed c P T B t R r Q v u H A Y F ω i ≤ W.bill P r Q v u ω := by
  filter_upwards [c.balance_le,W.routes] with ω hb hw
  intro N F hy hF hC I hI ht
  have h₁ (i) (hi : i ∈ I) := (hw.2.2 i (ht hi)).1
  have h₂ (i) (hi : i ∈ I) := h.choice (Y := Y) (ω := ω) (hI hi)
  let G := W.test r
  let s := G ω + 2*W.budget ω/r
  have hs : 0 ≤ s := add_nonneg ((W.unit r).bounds ω).1
    (div_nonneg (mul_nonneg (by norm_num) hw.1) (Nat.cast_nonneg _))
  have hz (i) (hi : i ∈ I) :
      owed c P T B t R r Q v u H A Y F ω i ≤ s +
        hit c P T B t R r u G (place c (Y ω) T B i) (offset c (Y ω) T B i) ω := by
    have hn : (i+1)*T ≤ N := (Nat.le_div_iff_mul_le h.time_pos).mp
      (Finset.mem_range.mp (Finset.mem_filter.mp (hI hi)).1)
    have hv := slow_payment h.spacing h.near h.connects h.duration h.long hn hy hF hC
      W.fixed (W.covers _ (h₁ i hi)) hb (hw.2.2 i (ht hi)).2 hw.1 h.level h.positive h.price
    have hh : ind (failureAt c P T B t R r u H (place c (Y ω) T B i)
          (offset c (Y ω) T B i)) ω ≤
        ind (missed c P T B t R r Q v u H (place c (Y ω) T B i)) ω := by
      rw [ind_eq,ind_eq]
      split
      · rename_i hm
        rw [ite_eq_left (show ω ∈ missed c P T B t R r Q v u H (place c (Y ω) T B i)
          from mem_iUnion₂.mpr ⟨_,h₂ i hi,hm⟩)]
      split <;> norm_num
    unfold owed
    unfold s G Window.test
    linarith only [hv,hh]
  apply (Finset.sum_le_sum hz).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  have hi : I.card ≤ m := (Finset.card_le_card ht).trans (by simp)
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hs)
    (chosen_le (W.unit r) h₁ h₂ _ _ _ _)

theorem owed_le (c : Setup) (Y : Inputs → ℤ → ℤ) (ω : Inputs) (hF : Monotone F) (i : ℕ) :
    owed c P T B t R r Q v u H A Y F ω i ≤ 1 := by
  have ha := h.positive
  have hp := gain_nonneg hF T i
  unfold owed
  apply (sub_le_self _ (by positivity)).trans
  rw [ind_eq]
  split <;> linarith

end Parameters

end
end KPZ.SlowIntervals
