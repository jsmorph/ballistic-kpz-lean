module

public import KPZ.Hull.Subsequence

@[expose] public section

namespace KPZ.Hull

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests

def meanX (c : Setup) (P T R : ℕ) (h : ℝ) := ∫ ω, X c P T R h ω ∂inputs c.Λ

def speedX (c : Setup) (P T R : ℕ) (h : ℝ) :=
  (∫ ω, (chooseJ c P T R Set.univ h ω:ℝ) ∂inputs c.Λ) / (T+buffer P:ℕ)

def MeanBound (F : Filter ℕ) (C : ℕ → Setup) (P : ℕ) (h K : ℝ) : Prop :=
  ∀ R : ℕ, 2 ≤ R → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in F, meanX (C n) P T R h ≤ (K+ε)*T

variable {U : Ultrafilter ℕ} {C : ℕ → Setup} {P J R T : ℕ} {c : Setup} {h K x ε δ : ℝ}

theorem meanX_eq (ha : Allowed c P T R Set.univ) (h : ℝ) :
    meanX c P T R h = h*(select ha h).meanJ-(select ha h).meanQ := select_mean ha h

theorem speedX_abs (ha : Allowed c P T R Set.univ) (h : ℝ) :
    |speedX c P T R h| ≤ R := by
  have hb := buffer_pos P
  have ht : (0:ℝ) < (T+buffer P:ℕ) := by positivity
  change |(select ha h).meanJ/(T+buffer P:ℕ)| ≤ _
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
  exact (select ha h).meanJ_le.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity))

theorem selected_rate (ha : Allowed c P T R Set.univ)
    (hv : |speedX c P T R h - x| < δ) :
    |(select ha h).meanJ-x*(T+buffer P:ℕ)| ≤ δ*(T+buffer P:ℕ) := by
  have hb := buffer_pos P
  have ht : (0:ℝ) < (T+buffer P:ℕ) := by positivity
  change |(select ha h).meanJ/(T+buffer P:ℕ)-x| < δ at hv
  rw [div_sub' ht.ne',mul_comm _ x,abs_div,abs_of_pos ht,div_lt_iff₀ ht] at hv
  exact hv.le

theorem selected_upper (ha : Allowed c P T R Set.univ)
    (hv : |speedX c P T R h - x| < δ) (hd : |h| * δ ≤ ε)
    (he : (K+ε)*(T+buffer P:ℕ) ≤ meanX c P T R h) :
    (select ha h).meanQ ≤ (h*x-K)*(T+buffer P:ℕ) := by
  have hm := mul_le_mul_of_nonneg_left (selected_rate ha hv) (abs_nonneg h)
  rw [← abs_mul] at hm
  rw [meanX_eq ha] at he
  linarith only [(abs_le.mp hm).2,he,
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (T+buffer P))]

theorem separated_limit (hs : Spacing J P) (hr : 2 ≤ R) (he : 0 < ε)
    (hbad : ∃ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), (K+ε)*T ≤ meanX (C n) P T R h) :
    ∃ x : ℝ, |x| ≤ R ∧ (x,h*x-(K+ε/2)) ∈ attainable (U:Filter ℕ) C P := by
  have hh : ∃ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ),
      (K+ε)*T ≤ meanX (C n) P T R h ∧ |speedX (C n) P T R h| ≤ R := by
    refine (hbad.and_eventually (eventually_ge_atTop (buffer P))).mono fun T hT => ?_
    exact hT.1.mono fun n hn => ⟨hn,speedX_abs (allowed _ hs hr
      ((buffer_wide P).trans hT.2)) _⟩
  obtain ⟨x,hx,hx'⟩ := two_limits hh
  refine ⟨x,hx,?_⟩
  intro η hη
  let δ := min η ((ε/4)/(|h|+1))
  have hd : 0 < δ := lt_min hη (by positivity)
  have hδ : δ ≤ η := min_le_left _ _
  have he' : |h| * δ ≤ ε/4 := by
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans
    exact (le_div_iff₀' (by positivity : 0 < |h|+1)).mp (min_le_right _ _)
  have h₁ := eventual_fee P R hη
  have h₂ := eventual_small ((K+ε/2+ε/4)*buffer P) (show 0 < ε/4 by positivity)
  obtain ⟨T,hT,ht,hf,hk⟩ := ((hx' δ hd).and_eventually
    ((eventually_ge_atTop (buffer P)).and (h₁.and h₂))).exists
  have hb := buffer_pos P
  obtain ⟨w,hw⟩ := backup_plan hs ((buffer_wide P).trans ht)
  refine ⟨T+buffer P,reach P T R,uniformBound J P T R h,by omega,
    (uniformBound_pos _ _ _ _ _).le,?_⟩
  filter_upwards [hT] with n hn
  have ha := allowed (C n) hs hr ((buffer_wide P).trans ht)
  have hu : (K+ε/2+ε/4)*(T+buffer P:ℕ) ≤ meanX (C n) P T R h := by
    rw [Nat.cast_add]
    linarith only [hn.1,hk]
  refine ⟨_,selected ha hs hr ht (Set.mem_univ _) hw h hf ?_ ?_⟩
  · exact (selected_rate ha hn.2).trans (mul_le_mul_of_nonneg_right hδ (by positivity))
  exact (selected_upper ha hn.2 he' hu).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hη.le) (by positivity))

theorem Supports.upper (hs : Spacing J P) (hK : Supports (U:Filter ℕ) C P h K) :
    MeanBound (U:Filter ℕ) C P h K := by
  intro R hr ε he
  by_contra hh
  have hb := not_eventually.mp hh
  obtain ⟨x,_,hx⟩ := separated_limit (U := U) (C := C) (h := h) (K := K) hs hr he
    (hb.mono fun T ht => (Ultrafilter.eventually_not.mpr ht).mono fun n hn => (lt_of_not_ge hn).le)
  have hu := hK _ hx
  simp only at hu
  linarith

end
end KPZ.Hull
