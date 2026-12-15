module

public import KPZ.Delay.Reward
public import KPZ.SingleRing
public import KPZ.Independence

@[expose] public section

namespace KPZ.Delay

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

variable {M n L : ℕ} {B R : Box} {a c p q u v : History} {e j : ℤ}

theorem atoms {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {K : ℝ} (hK : 0 ≤ K) (A E : Set X) (F : X → X)
    (h : ∀ x ∈ A, ∃ y ∈ E, F y = x ∧ μ.real {x} ≤ K * ν.real {y}) :
    μ.real A ≤ K * ν.real E := by
  classical
  choose y hy hF hμ using (fun x : A => h x x.property)
  have inj : Function.Injective y := by
    intro x x' he
    exact Subtype.ext ((hF x).symm.trans ((congrArg F he).trans (hF x')))
  have sub : (⋃ x, {y x}) ⊆ E := by
    intro z hz
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hz
    exact (show z = y x from hx).symm ▸ hy x
  have hu : A = ⋃ x : A, {(x : X)} := by ext; simp
  have h' : μ A ≤ ENNReal.ofReal K * ν E := by
    refine le_trans ?_ (mul_le_mul_right (measure_mono sub) (ENNReal.ofReal K))
    conv_lhs => rw [hu]
    rw [measure_iUnion (fun i j hij => Set.disjoint_singleton.mpr
        (mt Subtype.ext hij)) (fun _ => measurableSet_singleton _),
      measure_iUnion (fun i j hij => Set.disjoint_singleton.mpr (inj.ne hij))
        (fun _ => measurableSet_singleton _),← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro x
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK]
    exact hμ x
  have ht := ENNReal.toReal_mono (by finiteness) h'
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] at ht
  exact ht

def cost (L : ℕ) := Real.exp 1 * ((L:ℝ)+2)^2

theorem cost_pos (L : ℕ) : 0 < cost L := by unfold cost; positivity

theorem pair_atom (B R : Box) (ha : ∀ x ∈ a, x ∈ B) :
    ((historyLaw B 1).prod (historyLaw R 1)).real {(a,c)} =
      Real.exp (-B.card : ℝ) / a.length.factorial *
        (historyLaw R 1).real {c} := by
  rw [← Set.singleton_prod_singleton,measureReal_prod_prod,Measure.real,history_atom _ ha,weight]
  simp only [NNReal.coe_one,mul_one,one_pow]
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem inserted_atom (he : e ∉ B) (ha : ∀ x ∈ a, x ∈ B)
    (hv : ∀ x ∈ v, x ∈ insert e B) (hle : a.length ≤ L) (heq : v.length = a.length+2) :
    ((historyLaw B 1).prod (historyLaw R 1)).real {(a,c)} ≤
      cost L * ((historyLaw (insert e B) 1).prod (historyLaw R 1)).real {(v,c)} := by
  rw [pair_atom _ _ ha,pair_atom _ _ hv,Finset.card_insert_of_notMem he,heq,
    Nat.factorial_succ,Nat.factorial_succ,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  simp only [cost,Nat.cast_add,Nat.cast_one]
  have h₁ : (a.length:ℝ) ≤ L := by exact_mod_cast hle
  have h₂ : ((a.length:ℝ)+1+1) * ((a.length:ℝ)+1) ≤ ((L:ℝ)+2)^2 := by
    rw [sq]
    apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  push_cast
  rw [show -((B.card:ℝ)+1) = -1 + -(B.card:ℝ) by ring,Real.exp_add,Real.exp_neg 1]
  field_simp
  nlinarith

end
end KPZ.Delay
