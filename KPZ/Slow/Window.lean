module

public import KPZ.Slow.Rate

@[expose] public section

namespace KPZ.SlowIntervals

open MeasureTheory Set Filter Penalty Road Local Junction Tests Activation Trials Access
open scoped Classical
noncomputable section

variable {c : Setup} {J P T B t R r Q m N i : ℕ} {z x : Point} {ω : Inputs}
  {k : ℤ} {H p A v u L ε : ℝ} {Z : Finset Point} {S : Set Point} {G D : Inputs → ℝ}
variable {Y : Inputs → ℤ → ℤ} {start₀ a j d : ℕ} {F : ℕ → ℝ} {b δ : ℝ}

structure Window (c : Setup) (Y : Inputs → ℤ → ℤ) (T B t R m a : ℕ) (L : ℝ) where
  ends : Ends
  region : Set Point
  sites : Finset Point
  budget : Inputs → ℝ
  fixed : ends.Fixed region
  card : (sites.card:ℝ) ≤ (L*m)^2
  covers : ∀ z ∈ sites, zone c T B t R z ⊆ region
  int : Integrable budget (inputs c.Λ)
  mean : 2*(∫ ω, budget ω ∂inputs c.Λ) ≤ L^2
  routes : ∀ᵐ ω ∂inputs c.Λ, 0 ≤ budget ω ∧ ends.Detour c region budget ω ∧
    ∀ i ∈ Finset.Ico a (a+m), place c (Y ω) T B i ∈ sites ∧ ends.Spans c (Y ω) T i ω (budget ω)

namespace Window

variable (W : Window c Y T B t R m a L)

def test (r : ℕ) := W.ends.witness c W.region r

def bill (P r Q : ℕ) (v u : ℝ) (ω : Inputs) :=
  (m:ℝ)*(W.test r ω + 2*W.budget ω/r) +
    opportunities c P T B t R r Q v u (W.test r) W.sites ω

theorem unit (r : ℕ) : UnitTest (W.test r) := W.ends.unit c W.region r

theorem test_bound (hr : 0 < r) :
    (∫ ω, W.test r ω ∂inputs c.Λ) ≤ L^2/r :=
  (Ends.integral W.int (Nat.cast_pos.mpr hr)
    (W.routes.mono fun _ h => h.2.1)).trans (div_le_div_of_nonneg_right W.mean (by positivity))

theorem bill_int (P r Q : ℕ) (v u : ℝ) : Integrable (W.bill P r Q v u) (inputs c.Λ) :=
  ((((W.unit r).int _).add ((W.int.const_mul _).div_const _)).const_mul _).add
    (opportunities_int (W.unit r) c P T B t R r Q v u W.sites)

theorem bill_nonneg (P r Q : ℕ) (v u : ℝ) :
    ∀ᵐ ω ∂inputs c.Λ, 0 ≤ W.bill P r Q v u ω := by
  filter_upwards [W.routes] with ω h
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg m)
    (add_nonneg ((W.unit r).bounds ω).1 (div_nonneg (mul_nonneg (by norm_num) h.1)
      (Nat.cast_nonneg r)))) (opportunities_nonneg (W.unit r) _ _ _ _ _ _ _ _ _ _ _ _)

theorem bill_bound (hB : nodeRadius P ≤ B) (hT : B ≤ T) (hQ : T ≤ Q*B)
    (ht : t ≤ T) (ht' : 4*nodeRadius P < t) (hv : v ≤ R) (hr : 0 < r) (u : ℝ) :
    (∫ ω, W.bill P r Q v u ω ∂inputs c.Λ) ≤ rate R Q L r*m := by
  have hg := W.test_bound hr
  have hm : ∀ z ∈ W.sites, Increasing (zone c T B t R z) (W.test r) :=
    fun z hz => (W.fixed.increasing c r).mono (W.covers z hz)
  have hx := expected hB hT hQ ht ht' hv (W.unit r) hm hr W.card u hg
  have hd := div_le_div_of_nonneg_right W.mean (Nat.cast_nonneg (α := ℝ) r)
  have hi : Integrable (fun ω => W.test r ω + 2*W.budget ω/r) (inputs c.Λ) :=
    ((W.unit r).int _).add ((W.int.const_mul _).div_const _)
  unfold bill
  rw [integral_add (hi.const_mul (m:ℝ))
    (opportunities_int (W.unit r) c P T B t R r Q v u W.sites),integral_const_mul,
    integral_add ((W.unit r).int _) ((W.int.const_mul _).div_const _),integral_div,integral_const_mul]
  unfold rate
  exact (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hg hd) (Nat.cast_nonneg m))
    hx).trans_eq (by ring)

end Window

end
end KPZ.SlowIntervals
