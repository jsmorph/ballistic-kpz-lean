module

public import KPZ.Response.TransferWeight
public import Mathlib.Probability.Independence.Integration

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration
open scoped ENNReal

namespace Usable

open ProbabilityTheory

variable {n : ℕ}

abbrev Chain (n : ℕ) := Fin (n+1) → ℤ
abbrev Jumps (n : ℕ) := Fin n → ℤ
abbrev Layers (n : ℕ) := Fin n → Slice

def chain (x : ℤ) (j : Jumps n) : Chain n :=
  Fin.induction (motive := fun _ => ℤ) x (fun i a => a + j i)

def jumps (x : Chain n) (i : Fin n) := x i.succ - x i.castSucc

theorem recover (x : Chain n) : chain (x 0) (jumps x) = x := by
  ext1 i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [chain,Fin.induction_succ]
    change chain (x 0) (jumps x) i.castSucc + jumps x i = _
    rw [ih,jumps,add_sub_cancel]

theorem route_sum (a : ℤ → ℝ≥0∞) (n : ℕ) :
    ∑' j : Jumps n, ∏ i, a (j i) = (∑' d, a d)^n := by
  induction n with
  | zero => simp [Jumps]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).tsum_eq,tsum_prod']
    simp only [Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,
      ENNReal.tsum_mul_left,ih,ENNReal.tsum_mul_right,pow_succ']

def layers (t : ℝ≥0) (n : ℕ) : Measure (Layers n) :=
  Measure.pi (fun _ => clocks t)

instance (t : ℝ≥0) (n : ℕ) : IsProbabilityMeasure (layers t n) := by
  unfold layers
  infer_instance

def product (F : ℤ → ℤ → Slice → ℝ≥0∞) (x : ℤ) (j : Jumps n) (ω : Layers n) :=
  ∏ i, F (chain x j i.castSucc) (j i) (ω i)

variable {F : ℤ → ℤ → Slice → ℝ≥0∞} {t : ℝ≥0} {a : ℤ → ℝ≥0∞}

theorem product_measurable (hm : ∀ x d, Measurable (F x d)) (x : ℤ) (j : Jumps n) :
    Measurable (product F x j) :=
  Finset.measurable_fun_prod _ (fun _ _ => (hm _ _).comp (measurable_pi_apply _))

theorem product_integral (hm : ∀ x d, Measurable (F x d))
    (h : ∀ x d, (∫⁻ ω, F x d ω ∂clocks t) ≤ a d) (x : ℤ) (j : Jumps n) :
    (∫⁻ ω, product F x j ω ∂layers t n) ≤ ∏ i, a (j i) := by
  let G (i : Fin n) := F (chain x j i.castSucc) (j i)
  have hi : iIndepFun (fun i (ω : Layers n) => G i (ω i)) (layers t n) :=
    iIndepFun_pi (X := G) fun _ => (hm _ _).aemeasurable
  unfold product
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
    (fun _ => (hm _ _).comp (measurable_pi_apply _))]
  apply Finset.prod_le_prod
  intro i _
  exact ((measurePreserving_eval (fun _ : Fin n => clocks t) i).lintegral_comp
    (hm _ _)).le.trans (h _ _)

theorem chain_sum (hm : ∀ x d, Measurable (F x d))
    (h : ∀ x d, (∫⁻ ω, F x d ω ∂clocks t) ≤ a d) (x : ℤ) (n : ℕ) :
    (∫⁻ ω, ∑' j : Jumps n, product F x j ω ∂layers t n) ≤ (∑' d, a d)^n := by
  rw [lintegral_tsum (fun j => (product_measurable hm x j).aemeasurable),← route_sum]
  exact tsum_le_tsum (product_integral hm h x)

end Usable

end Response

end
end KPZ
