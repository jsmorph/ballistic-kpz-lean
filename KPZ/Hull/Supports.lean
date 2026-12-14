module

public import KPZ.Hull.Mixtures

@[expose] public section

namespace KPZ.Hull

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests

def Supports (F : Filter ℕ) (C : ℕ → Setup) (P : ℕ) (h K : ℝ) :=
  ∀ x ∈ attainable F C P, h*x.1-x.2 ≤ K

def Bounds (c : Setup) (U L : ℝ) : Prop :=
  |pace c * U| < (c.Λ:ℝ)^10 ∧ L ≤ penalty c U

variable {F : Filter ℕ} {C : ℕ → Setup} {P t r : ℕ} {h K U L : ℝ} {c : Setup}

theorem Supports.reflect (hs : Supports F C P h K) : Supports F C P (-h) K := by
  rintro ⟨u,v⟩ hx
  simpa only [mul_neg,neg_mul] using hs _ (Hull.reflect hx)

theorem Supports.mono (hs : Supports F C P h K) {K' : ℝ} (hK : K ≤ K') :
    Supports F C P h K' := fun x hx => (hs x hx).trans hK

theorem zero_support [F.NeBot] : Supports F C P 0 0 := by
  intro x hx
  simpa only [zero_mul,zero_sub,neg_nonpos] using nonneg hx

theorem limit_support [F.NeBot]
    (hb : ∀ᶠ n in F, ∀ t r, 0 < t → ∀ a : Strategy (C n) P t r,
      h*a.meanJ-K*t ≤ a.meanQ+a.meanE) :
    Supports F C P h K := by
  intro x hx
  by_contra! hh
  let ε := (h*x.1-x.2-K)/(|h|+3)
  have he : 0 < ε := div_pos (sub_pos.mpr hh) (by positivity)
  have he' : ε*(|h|+3) = h*x.1-x.2-K := div_mul_cancel₀ _ (by positivity)
  obtain ⟨t,r,M,ht,_,ha⟩ := hx ε he
  obtain ⟨n,hb',a,ha'⟩ := (hb.and ha).exists
  have hl := hb' _ _ ht a
  have hq := ha'.meanQ ht
  have he'' := ha'.meanE ht
  have hv := mul_le_mul_of_nonneg_left (ha'.meanJ ht) (abs_nonneg h)
  rw [← abs_mul] at hv
  have hx' : h*(a.meanJ/t)-K ≤ a.meanQ/t+a.meanE/t := by
    have ht' : (0:ℝ) < t := by positivity
    field_simp
    linarith only [hl]
  linarith only [hx',hq,he'',(abs_le.mp hv).1,he,he']

theorem support_slope (hc : Bounds c U L) :
    ∃ A B : ℝ, 0 ≤ B ∧ L ≤ A*U-B ∧ ∀ P t r, 0 < t →
      ∀ a : Strategy c P t r, A*a.meanJ-B*t ≤ a.meanQ+a.meanE := by
  obtain ⟨p,hp⟩ := price_support c.valid hc.1
  let A := p*c.f.drift/c.β
  let B := (V c.Λ p-v c.Λ)*tick c/c.β
  have hβ := c.positive
  have hk := tick_pos c
  have hd := sub_nonneg.mpr (v_le_V c.valid p)
  refine ⟨A,B,div_nonneg (mul_nonneg hd hk.le) hβ.le,hc.2.trans_eq ?_,?_⟩
  · unfold A B penalty Penalty.deficit
    rw [hp]
    unfold pace
    field_simp
    ring
  intro P t r ht a
  have hi := a.tilt_bound ht p
  unfold A B
  field_simp
  linarith only [hi]

theorem Bounds.estimate (hc : Bounds c U L) (hu : 0 < U) (hl : 0 ≤ L)
    (ht : 0 < t) (a : Strategy c P t r) :
    L/U*a.meanJ-L*t ≤ a.meanQ+a.meanE := by
  have he : L/U*a.meanJ-L*t = L/U*(a.meanJ-U*t) := by field_simp
  rw [he]
  rcases le_total a.meanJ (U*t) with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hl hu.le)
      (sub_nonpos.mpr h)).trans (a.nonnegative ht)
  obtain ⟨A,B,hB,ha,hb⟩ := support_slope hc
  have hA : L/U ≤ A := (div_le_iff₀ hu).mpr (by linarith only [ha,hB])
  apply (mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr h)).trans
  linarith only [hb _ _ _ ht a,mul_nonneg (hl.trans ha) (Nat.cast_nonneg (α := ℝ) t)]

theorem positive_support [F.NeBot] (hu : 0 < U) (hl : 0 ≤ L)
    (hc : ∀ᶠ n in F, Bounds (C n) U L) : Supports F C P (L/U) L := by
  apply limit_support
  filter_upwards [hc] with n hn t r ht a
  exact hn.estimate hu hl ht a

theorem coercive [F.NeBot] (hu : 0 < U) (hl : 0 ≤ L)
    (hc : ∀ᶠ n in F, Bounds (C n) U L) {x : ℝ × ℝ} (hx : x ∈ attainable F C P) :
    L * max 0 (|x.1|/U-1) ≤ x.2 := by
  have hs := positive_support (P := P) hu hl hc
  rcases le_total (|x.1|/U-1) 0 with h|h
  · simpa only [max_eq_left h,mul_zero] using nonneg hx
  rw [max_eq_right h,mul_sub,mul_one,← mul_div_assoc,← div_mul_eq_mul_div]
  rcases le_total 0 x.1 with hx'|hx'
  · rw [abs_of_nonneg hx']
    linarith only [hs _ hx]
  rw [abs_of_nonpos hx']
  linarith only [hs.reflect _ hx]

end
end KPZ.Hull
