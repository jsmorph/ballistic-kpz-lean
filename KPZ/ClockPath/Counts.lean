module

public import KPZ.ClockPath.Independence
public import KPZ.ClockPath.Right
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

@[expose] public section

namespace KPZ.ClockPath

open Intervals MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

theorem history_law (t : ℝ≥0) : MeasurePreserving (history t) process (clocks t) := by
  have h : MeasurePreserving (fun ξ : Timeline => ξ (0,t)) process (clocks t) := by
    simpa only [duration,sub_zero,Real.toNNReal_coe] using clock_law 0 t
  exact h.congr (measurable_history _) (by filter_upwards [exact_history t] with ξ hξ using hξ.symm)

def count (i : ℤ) (t : ℝ≥0) (ξ : Timeline) := (history t ξ {i}).length

@[fun_prop] theorem measurable_count (i : ℤ) (t : ℝ≥0) : Measurable (count i t) :=
  Measurable.of_discrete.comp ((measurable_pi_apply _).comp (measurable_history t))

@[simp] theorem count_zero (i : ℤ) (ξ : Timeline) : count i 0 ξ = 0 := by
  simp [count,history_zero le_rfl,empty]

theorem count_independent : iIndepFun (fun i ξ t => count i t ξ) process := by
  exact (independent_sites history exact_history).comp
    (fun _ p (t : ℝ≥0) => (p t).length)
    fun _ => Measurable.of_eval fun _ => Measurable.of_discrete.comp (measurable_pi_apply _)

theorem increment (i : ℤ) {s t : ℝ≥0} (h : s ≤ t) :
    (fun ξ : Timeline => count i t ξ - count i s ξ) =ᵐ[process]
      (fun ξ => (ξ (s,t) {i}).length) := by
  filter_upwards [exact_history s,exact_history t,concat s.coe_nonneg (NNReal.coe_le_coe.mpr h)]
    with ξ hs ht he
  simp [count,hs,ht,he,join]

theorem increment_law (i : ℤ) {s t : ℝ≥0} (h : s ≤ t) :
    MeasurePreserving (fun ξ => count i t ξ - count i s ξ) process (poissonMeasure (t-s)) := by
  have hp := ((Witness.length_law {i} (duration s t)).comp
    (clocks_in _ {i})).comp (clock_law s t)
  have he : duration s t = t-s := by simp [duration, ← NNReal.coe_sub h]
  simp only [he,Finset.card_singleton,Nat.cast_one,one_mul] at hp
  exact hp.congr (by fun_prop) (increment i h).symm

private theorem independent_of_constant {ι : Type} {f : ι → Timeline → ℕ} {P : ι → Prop}
    (hc : ∀ i, ¬ P i → ∀ ξ, f i ξ = 0)
    (h : ∀ I : Finset ι, (∀ i ∈ I, P i) → iIndepFun (fun i : I => f i) process) :
    iIndepFun f process := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro I A
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    intro hA
    by_cases hp : ∀ i ∈ I, P i
    · have ht := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (h I hp) I.attach
        (sets := fun i => A i) (fun i _ => hA _ i.property)
      rw [Finset.prod_attach I (fun i => process (f i ⁻¹' A i))] at ht
      rw [← ht]
      congr 1
      ext ξ
      simp
    push Not at hp
    obtain ⟨i,hi,hp⟩ := hp
    have ht := ih _ (Finset.erase_ssubset hi) (fun j hj => hA j (Finset.mem_of_mem_erase hj))
    rw [← Finset.mul_prod_erase _ _ hi,← ht]
    conv_lhs => rw [← Finset.insert_erase hi, Finset.set_biInter_insert]
    by_cases he : 0 ∈ A i
    · rw [show f i ⁻¹' A i = Set.univ by ext ξ; simp [hc i hp ξ,he]]
      simp
    · rw [show f i ⁻¹' A i = ∅ by ext ξ; simp [hc i hp ξ,he]]
      simp

theorem count_increments (i : ℤ) : HasIndepIncrements (count i) process := by
  intro n t ht
  apply independent_of_constant (P := fun j : Fin n => t j.castSucc < t j.succ)
  · intro j hj ξ
    have he := le_antisymm (ht (Fin.castSucc_le_succ j)) (le_of_not_gt hj)
    simp only [he,tsub_self]
  intro I hI
  let q : I → Interval := fun j => (t j.val.castSucc,t j.val.succ)
  have hs : Separated q := by
    intro j k hjk
    rcases lt_or_gt_of_ne (show j.val ≠ k.val from mt Subtype.ext hjk) with h|h
    · left; exact NNReal.coe_le_coe.mpr (ht h)
    · right; exact NNReal.coe_le_coe.mpr (ht h)
  have hi := independent (q := q) (fun j => NNReal.coe_lt_coe.mpr (hI j j.property)) hs
  refine (iIndepFun_congr (fun j : I => increment i (ht (Fin.castSucc_le_succ j.val)))).mpr ?_
  exact hi.comp (fun _ ω => (ω {i}).length)
    fun _ => Measurable.of_discrete.comp (measurable_pi_apply _)

end
end KPZ.ClockPath
