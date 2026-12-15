module

public import KPZ.Delay.Uniform.Meeting

@[expose] public section

namespace KPZ.Delay.Uniform

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Response Equilibrium
noncomputable section

variable {ρ : ProbabilityMeasure Profile} {ω : Slice} {t n s T : ℝ≥0} {m M U L H : ℕ}
  {x y d : ℤ} {p q : History} {A B C D ε u r δ η : ℝ}

def quiet (d : ℤ) (p : History) := restrict ({0,d} : Box) p = []

private theorem fixed {w : List Move} (hp : Path p x w) (hx : x ∉ p) : endpoint x w = x := by
  induction hp with
  | nil => rfl
  | skip _ _ ih => exact ih fun he => hx (List.mem_cons_of_mem _ he)
  | act m _ => exact (hx (List.mem_cons_self ..)).elim

private theorem before (hd : 0 < d) (hp : quiet d p) (M : ℕ) (q : History) :
    ¬ Delay.Contact d (old M p) (old M q) := by
  have hh (x) (hx : x = 0 ∨ x = d) : x ∉ old M p := by
    intro h
    have hu : x ∈ restrict ({0,d} : Box) p :=
      mem_restrict.mpr ⟨(mem_restrict.mp h).1,by simpa⟩
    rw [show restrict ({0,d} : Box) p = [] from hp] at hu
    exact List.not_mem_nil hu
  rintro ⟨_,⟨_,⟨_,h,h₁,_⟩,_⟩,⟨_,⟨_,g,h₂,_⟩,_⟩⟩
  have ha := (fixed h (hh _ (Or.inl rfl))).symm.trans h₁
  have hb := (fixed g (hh _ (Or.inr rfl))).symm.trans h₂
  exact hd.ne (ha.trans hb.symm)

private theorem first_bound (hd : 0 < d) (M U L : ℕ) (p q : History) :
    Delay.value M d U L p q ≤ bit (¬ quiet d p) := by
  by_cases hp : quiet d p
  · rw [Delay.value,reserve_zero (before hd hp M q)]
    simp [bit,hp]
  simp only [bit,hp,not_false_eq_true,↓reduceIte]
  unfold Delay.value reserve
  apply (sub_le_self _ (mul_nonneg (by have := cost_pos L; positivity)
    (Finset.sum_nonneg fun _ _ => by unfold bit; split <;> norm_num))).trans
  exact (le_abs_self _).trans (bit_abs _)

private theorem idle (hd : 0 < d) (hs : s ≤ 1) (hM : d.natAbs ≤ M) :
    (historyLaw (extended M) s).real {p | ¬ quiet d p} ≤ 1-exp (-2) := by
  let S : Box := {0,d}
  have hS : S ⊆ extended M := by
    intro x hx
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_insert.mp hx with rfl|h
    · simp
    obtain rfl := Finset.mem_singleton.mp h
    simpa [mem_window] using hM
  have hm : MeasurePreserving (restrict S) (historyLaw (extended M) s) (historyLaw S s) :=
    ⟨.of_discrete,restrict_historyLaw hS s⟩
  change (historyLaw (extended M) s).real (restrict S ⁻¹' {[]})ᶜ ≤ _
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    hm.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  apply sub_le_sub_left
  have hcard : S.card = 2 := by
    unfold S
    rw [Finset.card_insert_of_notMem (by simpa using hd.ne)]
    simp
  rw [Measure.real,history_atom _ (by simp),weight]
  simp only [hcard,Nat.cast_ofNat,List.length_nil,pow_zero,mul_one,
    Nat.factorial_zero,Nat.cast_one,div_one,ENNReal.toReal_ofReal (exp_pos _).le]
  apply exp_monotone
  linarith [show (s:ℝ) ≤ 1 by exact_mod_cast hs]

private theorem valid (M U L : ℕ) (d : ℤ) (μ : Measure History) [IsFiniteMeasure μ]
    (q : History → History) (p : History → History) :
    Integrable (fun x => Delay.value M d U L (p x) (q x)) μ :=
  .of_bound Measurable.of_discrete.aestronglyMeasurable _
    (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact value_abs _ _ _ _ _ _)

private theorem conditional (hd : 0 < d) (hM : U + H ≤ M) (m L : ℕ) (p : History) :
    (∫ q, Delay.value M d U L (p ++ q) [] ∂historyLaw (extended M) m) ≤
      m * (historyLaw (window 0 M) 1).real (Trouble U H L) + bit (¬ quiet d p) := by
  have hstep (p q : History) : (∫ w, Delay.value M d U L (p ++ w) q - Delay.value M d U L p (w ++ q)
      ∂historyLaw (extended M) 1) ≤ (historyLaw (window 0 M) 1).real (Trouble U H L) := by
    simp_rw [value_step]
    rw [reserve_integral]
    exact sub_le_iff_le_add.mpr (price_bound hd hM p q L)
  have hh := telescope (value_abs M d U L) hstep m p []
  simp only [List.append_nil] at hh
  rw [integral_sub (valid _ _ _ _ _ _ _) (valid _ _ _ _ _ _ _)] at hh
  exact (sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl
    ((integral_mono (valid _ _ _ _ _ _ _) (integrable_const _) (first_bound hd M U L p)).trans_eq
      (by simp)))

private theorem terminal_value (hd : 0 < d) (hM : U + H ≤ M) (hs : s ≤ 1)
    (hM' : d.natAbs ≤ M) (m L : ℕ) :
    (∫ p, Delay.value M d U L p [] ∂historyLaw (extended M) (s+m)) ≤
      m * (historyLaw (window 0 M) 1).real (Trouble U H L) + (1-exp (-2)) := by
  let μ := historyLaw (extended M) s
  let ν := historyLaw (extended M) m
  have hI : Integrable (fun p : History × History => Delay.value M d U L (p.1 ++ p.2) [])
      (μ.prod ν) :=
    .of_bound Measurable.of_discrete.aestronglyMeasurable _
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact value_abs _ _ _ _ _ _)
  rw [← integral_preserving (append_historyLaw (extended M) s m)
      (show Measurable (fun p => Delay.value M d U L p []) from .of_discrete),integral_prod _ hI]
  have hb := bit_integrable (μ := μ) (fun p => ¬ quiet d p)
  refine (integral_mono hI.integral_prod_left ((integrable_const _).add hb)
    (conditional hd hM m L)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hb,bit_integral]
  simpa using add_le_add (le_refl ((m:ℝ) * (historyLaw (window 0 M) 1).real (Trouble U H L)))
    (idle hd hs hM')

theorem residual (hd : 0 < d) (hM : U + H ≤ M) (hM' : d.natAbs ≤ M) (hs : s ≤ 1)
    (m L : ℕ) :
    (historyLaw (window 0 M) (s+m)).real (Terminal d U) ≤
      m * (historyLaw (window 0 M) 1).real (Trouble U H L) + (1-exp (-2)) +
        2 * cost L * ∑ z ∈ window 0 U, (historyLaw (extended M) (s+m)).real
          {p | Pay M d (half z) p} := by
  have he := terminal_value hd hM hs hM' m L
  unfold Delay.value at he
  simp only [List.append_nil] at he
  rw [reserve_integral] at he
  rw [← (old_law M (s+m)).measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  refine (sub_le_iff_le_add.mp he).trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_)
    (by have := cost_pos L; positivity)
  exact measureReal_mono fun _ h => h.2

end
end KPZ.Delay.Uniform
