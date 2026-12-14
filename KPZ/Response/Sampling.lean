module

public import KPZ.Response.Opportunity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Trials

open scoped Classical

variable {Ω : Type} {n B k : ℕ} {L G : Fin n → Fin B → Set Ω} {U : Set Ω}

/-- Choose one radius in each block. -/
def select (L : Fin n → Fin B → Set Ω) (s : Fin n → Fin B) (i : Fin n) := L i (s i)

def misses (L : Fin n → Fin B → Set Ω) (ω : Ω) :=
  ∑ i, total (fun j => (L i j)ᶜ) ω

private theorem exp_half : exp (1/2) ≤ 2 := by
  have h := add_one_le_exp (-(1/2))
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
  linarith

private def cost (S : Set Ω) (ω : Ω) := if ω ∈ S then (0:ℝ) else 1/2

private theorem row_bound (hB : 0 < B) (R : Fin B → Set Ω) (ω : Ω) :
    (∑ j, exp (cost (R j) ω)) ≤ B * exp (total (fun j => (R j)ᶜ) ω / (B : ℝ)) := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  calc
    _ ≤ ∑ j, (1 + if ω ∈ (R j)ᶜ then (1:ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : ω ∈ R j
      · simp [cost,hj]
      · simpa [cost,hj,one_add_one_eq_two] using exp_half
    _ = B + (total (fun j => (R j)ᶜ) ω : ℝ) := by
      rw [Finset.sum_add_distrib,Finset.sum_boole]
      simp [total]
    _ = B * ((total (fun j => (R j)ᶜ) ω : ℝ) / B + 1) := by
      rw [mul_add,mul_div_cancel₀ _ hb.ne',mul_one,add_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) hb.le

private theorem list_bound (hB : 0 < B) (ω : Ω)
    (hf : 4 * misses L ω ≤ n * B) :
    (∑ s : Fin n → Fin B, ∏ i, exp (cost (L i (s i)) ω)) ≤
      (Fintype.card (Fin n → Fin B) : ℝ) * exp (n / (4:ℝ)) := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin B) (fun i j => exp (cost (L i j) ω))]
  refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun j _ => (exp_pos _).le))
    (fun i _ => row_bound hB (L i) ω)).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,← exp_sum,← Finset.sum_div,← Nat.cast_sum,
    Fintype.card_fun,Finset.card_univ,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < B)]
  have h : 4 * (misses L ω : ℝ) ≤ n * (B:ℝ) := by exact_mod_cast hf
  unfold misses at h
  linarith

private theorem short_cost (R : Fin n → Set Ω) (ω : Ω)
    (hn : 3*k ≤ n) (h : total R ω < k) : exp (n / (3:ℝ)) ≤ ∏ i, exp (cost (R i) ω) := by
  rw [← exp_sum, exp_le_exp]
  have he : (∑ i, cost (R i) ω) = (n - (total R ω : ℝ)) / 2 := by
    calc
      _ = ∑ i, (1 - if ω ∈ R i then (1:ℝ) else 0)/2 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : ω ∈ R i <;> simp [cost,hi]
      _ = _ := by simp [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_boole,total]
  rw [he]
  have ha : 3*(k:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (total R ω:ℝ) < k := by exact_mod_cast h
  linarith

private theorem short_lists (hB : 0 < B) (hn : 3*k ≤ n)
    (hf : ∀ ω ∈ U, 4 * misses L ω ≤ n * B) (ω : Ω) :
    (∑ s : Fin n → Fin B, (U ∩ {v | total (select L s) v < k}).indicator (1 : Ω → ℝ) ω) ≤
      (Fintype.card (Fin n → Fin B) : ℝ) * exp (-(k:ℝ)/4) := by
  by_cases hU : ω ∈ U
  · apply le_of_mul_le_mul_right _ (exp_pos (n / (3:ℝ)))
    rw [Finset.sum_mul]
    refine le_trans ?_ ((list_bound hB ω (hf ω hU)).trans ?_)
    · apply Finset.sum_le_sum
      intro s _
      by_cases hs : total (select L s) ω < k
      · simp only [Set.indicator,Set.mem_inter_iff,Set.mem_ofPred_eq,hU,hs,and_self,
          ite_true,Pi.one_apply,one_mul]
        exact short_cost _ ω hn hs
      · rw [Set.indicator_of_notMem (by exact fun h => hs h.2),zero_mul]
        exact Finset.prod_nonneg fun i _ => (exp_pos _).le
    · rw [mul_assoc,← exp_add]
      have ha : 3*(k:ℝ) ≤ n := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  · simp [Set.indicator,hU]
    positivity

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Uniform independent choices in the blocks yield a fixed list with
exponentially small exceptional mass on the high-frequency event. -/
theorem sample (μ : Measure Ω) [IsFiniteMeasure μ] (hB : 0 < B) (hn : 3*k ≤ n)
    (hU : MeasurableSet U) (hL : ∀ i j, MeasurableSet (L i j))
    (hf : ∀ ω ∈ U, 4 * misses L ω ≤ n * B) :
    ∃ s : Fin n → Fin B, μ.real {ω | total (select L s) ω < k} ≤
      μ.real Uᶜ + exp (-(k:ℝ)/4) * μ.real Set.univ := by
  let T := fun s => U ∩ {ω | total (select L s) ω < k}
  let C := (Fintype.card (Fin n → Fin B) : ℝ)
  let Q := exp (-(k:ℝ)/4)
  have hT (s) : MeasurableSet (T s) :=
    hU.inter (measurableSet_lt (measurable_total (fun i => hL i (s i))) measurable_const)
  have hI (s) : Integrable ((T s).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (hT s)
  have hsum : (∑ s, μ.real (T s)) ≤ ∑ _ : Fin n → Fin B, Q * μ.real Set.univ := by
    calc
      _ = ∫ ω, ∑ s, (T s).indicator (1 : Ω → ℝ) ω ∂μ := by
        rw [integral_finsetSum _ (fun s _ => hI s)]
        exact Finset.sum_congr rfl (fun s _ => (integral_indicator_one (hT s)).symm)
      _ ≤ ∫ _, C * Q ∂μ := integral_mono
        (integrable_finsetSum _ (fun s _ => hI s)) (integrable_const _) (short_lists hB hn hf)
      _ = _ := by
        rw [integral_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,smul_eq_mul]
        unfold C
        ring
  have : Nonempty (Fin B) := ⟨⟨0,hB⟩⟩
  obtain ⟨s,_,hs⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨s, ?_⟩
  have hsub : {ω | total (select L s) ω < k} ⊆ Uᶜ ∪ T s :=
    fun ω hω => or_iff_not_imp_left.mpr fun hu => ⟨not_not.mp hu,hω⟩
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hs))

theorem select_failure (hB : 0 < B) (hn : 3*k ≤ n)
    (hU : MeasurableSet U) (hG : ∀ i j, MeasurableSet (G i j)) (hL : ∀ i j, MeasurableSet (L i j))
    (hf : ∀ ω ∈ U, 4 * misses L ω ≤ n * B) {A : ℝ} (hA : 0 ≤ A)
    (hforce : ∀ s, Forcing μ (select G s) (select L s) U A) :
    ∃ s, μ.real (failure (select G s)) ≤
      2 * μ.real Uᶜ + ((A / (1+A))^k + exp (-(k:ℝ)/4)) * μ.real Set.univ := by
  obtain ⟨s,hs⟩ := sample μ hB hn hU hL hf
  refine ⟨s, (failure_bound (fun i => hG i (s i)) (fun i => hL i (s i)) hA
    (hforce s) k).trans ?_⟩
  exact (add_le_add le_rfl hs).trans_eq (by ring)

end Trials

end Response

end
end KPZ
