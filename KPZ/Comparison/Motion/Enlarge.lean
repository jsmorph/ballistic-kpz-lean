module

public import KPZ.Comparison.Motion.Portion

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}

def Stable (S : Set ℝ) (K : ℝ) := ∀ a ∈ S, ∀ d ∈ S, a+K*(d-a) ∈ S

private def enlarge (S : Set ℝ) (K : ℝ) : ℕ → Set ℝ
  | 0 => S
  | k+1 => enlarge S K k ∪ Set.image2 (fun x y => x+K*(y-x)) (enlarge S K k) (enlarge S K k)

theorem stable (hS : S.Countable) (K : ℝ) :
    ∃ V : Set ℝ, V.Countable ∧ S ⊆ V ∧ Stable V K := by
  have hm : Monotone (enlarge S K) :=
    monotone_nat_of_le_succ fun i => Set.subset_union_left
  have hc (i : ℕ) : (enlarge S K i).Countable := by
    induction i with
    | zero => exact hS
    | succ i ih => exact ih.union (ih.image2 ih _)
  refine ⟨⋃ i, enlarge S K i,Set.countable_iUnion hc,Set.subset_iUnion (enlarge S K) 0,?_⟩
  intro a ha d hd
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hd
  apply Set.mem_iUnion.mpr
  exact ⟨max i j+1,Or.inr ⟨a,hm (le_max_left _ _) hi,d,hm (le_max_right _ _) hj,rfl⟩⟩

theorem Portion.expand (h : Portion S a d e f i o j k Δ ρ) (hc : Coherent S ρ)
    (ha : a ∈ S) (hd : d ∈ S) (hk : Stable S K) (hK : 2 ≤ K)
    (hl : 2*K*(f-e) ≤ d-a) : Nonempty (Expansion K h) := by
  have ht := h.time
  have h₀ : f-e < K*(f-e) := by
    linarith only [ht,mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr ht.le)]
  by_cases he : e+K*(f-e) ≤ d
  · exact h.grow_right hc ha hd (hk _ h.left _ h.right) (by linarith) he (by ring)
  exact h.grow_left hc ha hd (hk _ h.right _ h.left) (by linarith)
    (by linarith only [hl,he,ht]) (by ring)

theorem larger_cost (ht : 1 ≤ t) (h : t ≤ T) (hT : (T:ℝ) ≤ K*t) (hp : 0 < p)
    (n : ℝ≥0) (hr : 1 ≤ r) :
    costScale n T r p ≤ K*costScale n t r p := by
  have ht' := zero_lt_one.trans_le ht
  have hs := ht'.trans_le h
  have hb := beta_pos T
  have h₁ := Real.rpow_le_rpow (zero_le_one.trans (hr.trans (bracket_ge _ _ _)))
    (bracket_mono ht' h n r) hp.le
  have h₂ : beta T ≤ K*beta t := by
    have h₀ := (div_le_div_iff₀ (NNReal.coe_pos.mpr hs) (NNReal.coe_pos.mpr ht')).mp
      (beta_div_antitone ht' h)
    apply le_of_mul_le_mul_right _ (NNReal.coe_pos.mpr ht')
    linarith only [h₀,mul_le_mul_of_nonneg_left hT (beta_pos t).le]
  have h₃ := zero_lt_one.trans_le (hr.trans (bracket_ge n t r))
  exact (mul_le_mul h₁ h₂ hb.le (by positivity)).trans_eq (by unfold costScale; ring)

end
end KPZ.Comparison.Motion
