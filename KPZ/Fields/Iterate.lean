module

public import KPZ.Fields.Dyadic

@[expose] public section

namespace KPZ.Fields

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real

private theorem geometric_cap {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r^i ≤ (1-r)⁻¹ := by
  have hs := (summable_geometric_of_lt_one hr.le hr').sum_le_tsum
    (Finset.range n) fun _ _ => by positivity
  rwa [tsum_geometric_of_lt_one hr.le hr'] at hs

private theorem iteration {a : ℕ → ℝ} (ha : 0 ≤ a 0) {ε b : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (hε' : ∀ n, ε n ≤ 1) (hb : ∀ n, 0 ≤ b n)
    (h : ∀ n, (1-ε n)*a n ≤ a (n+1) + b n) (n : ℕ) :
    (1 - ∑ i ∈ Finset.range n, ε i) * a 0 ≤ a n + ∑ i ∈ Finset.range n, b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hε' n))
    have h₁ : 0 ≤ ε n * (∑ i ∈ Finset.range n, ε i) * a 0 :=
      mul_nonneg (mul_nonneg (hε n) (Finset.sum_nonneg fun _ _ => hε _)) ha
    have h₂ := mul_nonneg (hε n) (Finset.sum_nonneg (s := Finset.range n) (f := b)
      fun _ _ => hb _)
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linarith only [he,h₁,h₂,h n]

theorem relative_iteration {r P : ℝ} (hr : 0 < r) (hr' : r < 1) (hP : 0 < P)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/16) :
    ∃ D : ℝ, 0 < D ∧ ∀ a : ℕ → ℝ, ∀ U : ℝ, 0 ≤ a 0 → 0 ≤ U →
      (∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1/16 →
        (1-ε)*a n ≤ a (n+1) + U*r^n/ε^P) →
      ∀ n : ℕ, (1-τ)*a 0 ≤ a n + D*U := by
  let q := √r
  have hq : 0 < q := sqrt_pos.mpr hr
  have hq' : q < 1 := (sqrt_lt_sqrt hr.le hr').trans_eq sqrt_one
  let s := q^(1/P)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1 := rpow_lt_one hq.le hq' (by positivity)
  have hsP : s^P = q := by
    rw [show s = q^(1/P) from rfl,← rpow_mul hq.le,div_mul_cancel₀ _ hP.ne',rpow_one]
  let c := τ*(1-s)
  have hc : 0 < c := mul_pos hτ (sub_pos.mpr hs')
  have hd := sub_pos.mpr hq'
  refine ⟨(1-q)⁻¹/c^P,by positivity,?_⟩
  intro a U ha hU h n
  let ε (i : ℕ) := c*s^i
  let b (i : ℕ) := q^i * (U/c^P)
  have hε (i : ℕ) : 0 < ε i := by unfold ε; positivity
  have hε' (i : ℕ) : ε i ≤ 1/16 := by
    apply (mul_le_of_le_one_right hc.le (pow_le_one₀ hs.le hs'.le)).trans
    exact (mul_le_of_le_one_right hτ.le (sub_le_self _ hs.le)).trans hτ'
  have hstep (i : ℕ) : (1-ε i)*a i ≤ a (i+1) + b i := by
    apply (h i _ (hε i) (hε' i)).trans_eq
    unfold ε b
    rw [mul_rpow hc.le (pow_nonneg hs.le _),← rpow_natCast_mul hs.le,
      mul_comm (i : ℝ),rpow_mul_natCast hs.le,hsP]
    have he : r^i = q^i * q^i := by rw [← mul_pow]; exact congrArg (· ^ i) (mul_self_sqrt hr.le).symm
    rw [he]
    field_simp
  have hi := iteration ha (fun i => (hε i).le) (fun i => (hε' i).trans (by norm_num))
    (show ∀ i, 0 ≤ b i from fun i => by unfold b; positivity) hstep n
  have h₁ : ∑ i ∈ Finset.range n, ε i ≤ τ := by
    unfold ε
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (geometric_cap hs hs' n) hc.le).trans_eq
    unfold c
    field_simp [(sub_pos.mpr hs').ne']
  have h₂ : ∑ i ∈ Finset.range n, b i ≤ (1-q)⁻¹/c^P * U := by
    unfold b
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (geometric_cap hq hq' n) (by positivity)).trans_eq
      (by ring)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left h₁ _) ha).trans
    (hi.trans (add_le_add le_rfl h₂))

end
end KPZ.Fields
