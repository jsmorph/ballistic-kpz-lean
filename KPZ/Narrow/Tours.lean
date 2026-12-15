module

public import KPZ.Narrow.Chains

@[expose] public section

namespace KPZ.Narrow

open MeasureTheory Set Filter Penalty Road Local Junction KPZ.Lattice
open scoped Classical
noncomputable section

variable {x y z : Point} {f : Point → ℝ} {w : List Point}
  {c : Setup} {J P T : ℕ} {ω : Inputs} {K A : ℝ}

namespace Grid

variable (g : Grid)

open Comparison Savings

variable {n : ℕ}

def samples (c : Setup) (P T : ℕ) (A : ℝ) (x : Point) (ω : Inputs) :=
  g.gain c P T A ω x

def repeats (c : Setup) (P T : ℕ) (A : ℝ) (n : ℕ) :=
  collisions (g.samples c P T A) g.q A 0 (2*n)

theorem samples_measurable (c : Setup) (P T : ℕ) (A : ℝ) (x : Point) :
    Measurable (g.samples c P T A x) :=
  (high_measurable _).comp (c.saving_measurable _ _ _)

theorem samples_le (c : Setup) (P T : ℕ) (A : ℝ) (x : Point) (ω : Inputs) :
    g.samples c P T A x ω ≤ c.saving P T (g.site x) ω := by
  unfold samples gain Lattice.high
  split
  · exact le_rfl
  exact c.saving_nonneg _ _ _ _

theorem samples_independent (c : Setup) (hρ : 2*savingRadius P T < g.ρ) (A : ℝ) :
    ProbabilityTheory.iIndepFun (g.samples c P T A) (inputs c.Λ) :=
  separated_indep ((c.saving_range P T).high A) (f := g.site)
    (fun _ _ h => hρ.trans_le (g.site_gap h))

theorem repeats_mean (c : Setup) (hs : Spacing J P) (ht : 0 < T)
    (hρ : 2*savingRadius P T < g.ρ) (hA : 0 < A) (n : ℕ) :
    Integrable (g.repeats c P T A n) (inputs c.Λ) ∧
      (∫ ω, g.repeats c P T A n ω ∂inputs c.Λ) ≤
        collisionRate g.q (savingBound J P T) * ((2*n:ℕ)+1:ℝ) / A := by
  apply collisions_mean (g.samples_independent c hρ A) (g.samples_measurable _ _ _ _)
  · intro x u hu
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (c.saving_tail hs ht (g.site x) hu)
    intro ω h
    exact le_trans h (g.samples_le _ _ _ _ _ _)
  exact hA

theorem chain_bound {g : Narrow.Grid} (h : Conditions g c J P T K A ω) (n : ℕ) :
    upRight n (g.gain c P T A ω) ≤
      (g.price c P T K A ω 0 - g.price c P T K A ω (g.last n)) + g.repeats c P T A n ω := by
  apply upRight_le
  intro w hw
  rw [← List.sum_toFinset _ hw.nodup]
  have he (y) : high A (g.gain c P T A ω y) = g.gain c P T A ω y := by
    unfold gain Lattice.high
    split <;> simp_all only [ite_false,not_lt_of_ge h.cutoff]
  have hh := thin (chain_tour hw)
    (f := g.gain c P T A ω) (fun _ => high_nonneg h.cutoff _) h.cutoff g.q
  rw [Finset.sum_congr rfl (fun y _ => he y)] at hh
  exact hh.trans (add_le_add_left (retained_price h hw) _)

def flagList (c : Setup) (P T : ℕ) (A : ℝ) (n : ℕ) (ω : Inputs) :=
  bestList 0 (g.count n) 1 (g.flags c P T A ω)

def lightList (c : Setup) (P : ℕ) (K : ℝ) (n : ℕ) (ω : Inputs) :=
  bestList 0 (g.b*g.count n) 1 (fun z => high K (c.light P z ω))

def allowance (c : Setup) (P T : ℕ) (K A : ℝ) (n : ℕ) (ω : Inputs) :=
  (c.residual P 0 ω - c.residual P (g.base (g.last n)) ω) +
    g.fee P K * g.count n + 2*g.rate P K*g.flagList c P T A n ω +
    2*toll P*g.lightList c P K n ω

theorem price_le (c : Setup) (P T : ℕ) (hK : 0 ≤ K) (A : ℝ) (n : ℕ) (ω : Inputs) :
    g.price c P T K A ω 0 - g.price c P T K A ω (g.last n) ≤ g.allowance c P T K A n ω := by
  let f := fun z => high K (c.light P z ω)
  have hf : ∀ z, 0 ≤ f z := fun _ => high_nonneg hK _
  have h₁ := cumulative_le (g.flags_nn c P T A ω) (g.last_cone n)
  have h₂ := cumulative_le hf (g.from_zero (g.last_cone n))
  have he : (g.base (g.last n)).1.toNat = g.b*g.count n := by
    simp [last,base,Access.anchor,mul_comm]
    rw [← Nat.cast_mul,Int.toNat_natCast]
  rw [he] at h₂
  rw [show (g.last n).1.toNat = g.count n by simp [last]] at h₁
  have hb := cumulative_nonneg hf (Cone.refl 0)
  have hc := cumulative_nonneg (g.flags_nn c P T A ω) (Cone.refl 0)
  have ht := toll_pos P
  have hr := g.rate_nn P hK
  simp only [price,adjusted,allowance,flagList,lightList,
    show g.base 0 = 0 by ext <;> simp [base,Access.anchor],
    show (g.last n).1 = (g.count n:ℤ) from rfl,Int.cast_natCast,Prod.fst_zero,Int.cast_zero]
  unfold f at hb h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ hr,mul_le_mul_of_nonneg_left h₂ ht.le,
    mul_nonneg ht.le hb,mul_nonneg hr hc]

end Grid

end
end KPZ.Narrow
