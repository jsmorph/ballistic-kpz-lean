module

public import KPZ.ShortRows.Parameters

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields
namespace Recipe

variable {D δ H e : ℝ} {K : ℕ} {r s : ℝ≥0} {P : Recipe D}

theorem large.cost (h : P.large (base K)) (hR : P.reach ≤ base K) :
    P.reach ≤ P.score (base K) := by
  have h₁ : base K ≤ (base K)^P.p := by
    simpa using Real.rpow_le_rpow_of_exponent_le h.one P.power
  exact (hR.trans h₁).trans (le_mul_of_one_le_left ((zero_le_one.trans h.one).trans h₁) P.constant)

structure Ready (P : Recipe D) (δ H e : ℝ) (K : ℕ) (s r : ℝ≥0) : Prop where
  gap : 0 < δ
  separation : δ ≤ 1
  height : D+1 ≤ H
  tolerance : 0 < e
  fine : 20*e ≤ δ
  span : Span K s r
  wide : 1 ≤ spatialWidth s
  enough : P.large (base K)
  cheap : P.reach ≤ P.score (base K)
  error : 100*(P.charge K*beta s) ≤ e*beta r
  small : 20*(P.reach*spatialWidth s) ≤ e*spatialWidth r
  penalty : (20+10*D+2*H)*beta r ≤ δ*price s*spatialWidth r
  many : 100*(H+D+1)*(D+1)*beta r ≤ e*beta s*K
  loops : ∀ b, Loops P.width P.fee (P.target K b) s
  estimates : Estimates (D+1) (3*P.reach) P.C P.p s
  duration : P.C*P.post K true ≤ s

theorem ready (P : Recipe D) (hδ : 0 < δ) (hd : δ ≤ 1) (hH : D+1 ≤ H)
    (he : 0 < e) (hf : 20*e ≤ δ) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ s : ℝ≥0 in atTop,
    ∀ r : ℝ≥0, K*(s:ℝ) ≤ (r:ℝ) → (r:ℝ) ≤ 2*K*s → P.Ready δ H e K s r := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [P.large_atTop,P.small_ratio he,penalty hδ D H,many he D H,
    eventually_ge_atTop 1,ht.eventually_ge_atTop P.reach] with K hK hr hp hm hk hu
  have hloops : ∀ᶠ s : ℝ≥0 in atTop, ∀ b, Loops P.width P.fee (P.target K b) s :=
    eventually_all.mpr fun b => P.loops _ (hK.target b)
  have h₁ := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h₂ : P.reach ≤ base K := by
    change _ ≤ log (K:ℝ) at hu
    unfold base; linarith [P.reach_ge]
  filter_upwards [hp,hm,hloops,P.prices,eventually_ge_atTop 1,
    (spatialWidth_tendsto beta_growth).eventually_ge_atTop 1,
    h₁.eventually_ge_atTop (P.C*P.post K true)] with s h₃ h₄ hl hs hs' hw hh r h₅ h₆
  have hsp : Span K s r := ⟨hk,hs',h₅,h₆⟩
  exact ⟨hδ,hd,hH,he,hf,hsp,hw,hK,hK.cost h₂,(hr hsp).1,(hr hsp).2,
    h₃ hsp,h₄ hsp,hl,hs,hh⟩

theorem Ready.drift (h : P.Ready δ H e K s r) :
    2*D*spatialWidth r ≤ K*(P.reach*spatialWidth s) := by
  have ht := mul_le_mul_of_nonneg_left h.span.W (show 0 ≤ 2*D by linarith [P.size])
  have hu := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (zero_le_one.trans h.wide)
  unfold reach
  linarith only [ht,hu,mul_nonneg P.wide.le hu]

theorem Ready.cheap_price (h : P.Ready δ H e K s r) :
    price s*(P.reach*spatialWidth s) ≤ P.score (base K)*beta s := by
  rw [mul_left_comm,price_width h.span.pos]
  linarith only [mul_le_mul_of_nonneg_right h.cheap (beta_pos s).le,
    mul_pos (zero_lt_one.trans_le P.reach_ge) (beta_pos s)]

theorem Ready.magnitude (h : P.Ready δ H e K s r) :
    100*(H+D+1)*(D+1)*beta r ≤ e*(P.score (P.next (base K))*beta s)*K := by
  have ht := mul_nonneg h.tolerance.le (mul_nonneg (beta_pos s).le
    (Nat.cast_nonneg (α := ℝ) K))
  linarith only [h.many,mul_le_mul_of_nonneg_right h.enough.next.score ht]

def Ready.layout (h : P.Ready δ H e K s r) (u : ℝ) : Layout where
  r := r
  s := s
  u := u
  K := K
  D := D
  δ := δ
  H := H
  e := e
  L := P.score (base K)*beta s
  B := P.score (P.next (base K))*beta s
  F := P.charge K*beta s
  q := price s
  R := P.reach*spatialWidth s
  panels := h.span.count
  duration := h.span.pos
  span := h.span.start
  size := P.size
  separation := h.gap
  gap := h.separation
  threshold := h.height
  tolerance := h.tolerance
  fine := h.fine
  loss := mul_pos (zero_lt_one.trans_le h.enough.score) (beta_pos s)
  low := by
    have ht := mul_le_mul_of_nonneg_right h.enough.grow (beta_pos s).le
    linarith only [ht,mul_pos (zero_lt_one.trans_le h.enough.score) (beta_pos s)]
  high := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.enough.next.grow (beta_pos s).le
  price := price_pos h.span.pos
  close := mul_pos (zero_lt_one.trans_le P.reach_ge) (zero_lt_one.trans_le h.wide)
  cheap := h.cheap_price
  drift := h.drift
  small := h.small
  penalty := h.penalty
  error := h.error
  large := h.magnitude

theorem Ready.bounded (h : P.Ready δ H e K s r) (u : ℝ) :
    (h.layout u).saving ≤ 4*P.score (P.next (base K))*K := by
  rw [Layout.saving,div_le_iff₀ (h.layout u).Z_pos]
  change 4*(_*beta s)*K ≤ _*beta r
  have hh := mul_le_mul_of_nonneg_left (beta_mono h.span.pos h.span.le)
    (mul_nonneg (zero_le_one.trans h.enough.next.score) (Nat.cast_nonneg (α := ℝ) K))
  linarith only [hh]

end Recipe

end
end KPZ.ShortRows
