module

public import KPZ.Response.CellChains

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration
open scoped ENNReal

namespace Usable

variable {n : ℕ} {t : ℝ≥0} {r C : ℝ}

def index (t : ℝ≥0) (x : ℤ) := x / (cellSize t : ℤ)

def Segments (x : Chain n) (k : Fin n → ℕ) (ω : Layers n) : Prop :=
  ∀ i, (k i : WithBot ℕ) ≤ passageScore (x i.castSucc) (x i.succ) (ω i)

def exceeds (n : ℕ) (t : ℝ≥0) (r K : ℝ) (a : ℤ) : Set (Layers n) :=
  {ω | ∃ (x : Chain n) (k : Fin n → ℕ), index t (x 0) = a ∧ Segments x k ω ∧
    K * n ≤ ∑ i, charge t r (jumps (index t ∘ x) i) (k i)}

private theorem charge_product (ht : 0 < t) (x : Chain n) (k : Fin n → ℕ)
    {F : ℤ → ℤ → Slice → ℝ≥0∞} {ω : Layers n} (h : Segments x k ω)
    (hF : ∀ i a j, ∀ u ∈ cell (cellSize t) a, ∀ v ∈ cell (cellSize t) (a+j),
      ∀ l : ℕ, (l : WithBot ℕ) ≤ passageScore u v (ω i) →
        ENNReal.ofReal (exp (charge t r j l)) ≤ F a j (ω i)) :
    ENNReal.ofReal (exp (∑ i, charge t r (jumps (index t ∘ x) i) (k i))) ≤
      product F (index t (x 0)) (jumps (index t ∘ x)) ω := by
  let b := index t ∘ x
  rw [exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  change _ ≤ ∏ i, F (chain (b 0) (jumps b) i.castSucc) (jumps b i) (ω i)
  rw [recover]
  apply Finset.prod_le_prod
  intro i _
  refine hF i _ _ _ (mem_cell (cellSize_pos ht) (x i.castSucc)) (x i.succ) ?_ _ (h i)
  change x i.succ ∈ cell _ (b i.castSucc + jumps b i)
  rw [jumps,add_sub_cancel]
  exact mem_cell (cellSize_pos ht) _

def rate (r C : ℝ) := 1 + ∑' j, mass r C j

theorem rate_pos (r : ℝ) (hC : 0 < C) : 0 < rate r C :=
  add_pos_of_pos_of_nonneg one_pos (tsum_nonneg fun _ => by unfold mass; positivity)

private theorem rate_bound (hr : 0 < r) (hC : 0 < C) (n : ℕ) :
    (∑' j, ENNReal.ofReal (mass r C j))^n / ENNReal.ofReal (exp (rate r C * n)) ≤
      ENNReal.ofReal (exp (-(n:ℝ))) := by
  have hm (j : ℤ) : 0 ≤ mass r C j := by unfold mass; positivity
  have hh : 0 ≤ ∑' j, mass r C j := tsum_nonneg hm
  rw [← ENNReal.ofReal_tsum_of_nonneg hm (mass_summable hr),← ENNReal.ofReal_pow hh,
    ← ENNReal.ofReal_div_of_pos (exp_pos _)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (exp_pos _),← exp_add,rate,
    show -(n:ℝ) + (1 + ∑' j, mass r C j) * n = (n:ℝ)*(∑' j, mass r C j) by ring,
    exp_nat_mul]
  exact pow_le_pow_left₀ hh ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) _

theorem Transfer.tail (h : Transfer r C t) (ht : 0 < t) (hr : 0 < r)
    (hC : 0 < C) (a : ℤ) (n : ℕ) :
    (layers t n).real (exceeds n t r (rate r C) a) ≤ exp (-(n:ℝ)) := by
  choose F hm hi hf using h
  let W (ω : Layers n) := ∑' j : Jumps n, product F a j ω
  have hw : Measurable W := Measurable.tsum (product_measurable hm a)
  have he := ENNReal.ofReal_pos.mpr (exp_pos (rate r C * n))
  apply ENNReal.toReal_le_of_le_ofReal (exp_pos _).le
  refine le_trans ?_ ((meas_ge_le_lintegral_div hw.aemeasurable he.ne' ENNReal.ofReal_ne_top).trans
    ((ENNReal.div_le_div_right (chain_sum hm hi a n) _).trans (rate_bound hr hC n)))
  have hF := ae_all_iff.mpr fun i : Fin n =>
    (measurePreserving_eval (fun _ : Fin n => clocks t) i).quasiMeasurePreserving.ae
      (ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => hf p q)
  apply measure_mono_ae
  filter_upwards [hF] with ω hω
  rintro ⟨x,k,rfl,hx,hk⟩
  exact (ENNReal.ofReal_le_ofReal (exp_monotone hk)).trans
    ((charge_product ht x k hx hω).trans (le_tsum (fun j => product F (index t (x 0)) j ω) _))

end Usable

end Response

end
end KPZ
