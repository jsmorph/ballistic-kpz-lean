module

public import KPZ.PointScore

@[expose] public section

namespace KPZ

open MeasureTheory
open scoped NNReal

theorem measurable_unreachable (i j : ℤ) :
    MeasurableSet {ω | passageScore i j ω = ⊥} := by
  have he : {ω | passageScore i j ω = ⊥} =
      (⋃ k : ℕ, {ω | passageScore i j ω = ↑k})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_iUnion]
    rw [← not_iff_not,not_not]
    exact WithBot.ne_bot_iff_exists.trans (exists_congr fun _ => eq_comm)
  rw [he]
  exact (MeasurableSet.iUnion (passageScore_measurable i j)).compl

theorem measurable_score (i j : ℤ) :
    Measurable (fun ω => (↑((passageScore i j ω).unbotD 0) : ℝ)) := by
  let : MeasurableSpace (WithBot ℕ) := ⊤
  have h : Measurable (passageScore i j) := by
    apply measurable_to_countable'
    intro x
    cases x using WithBot.recBotCoe with
    | bot => exact measurable_unreachable i j
    | coe k => exact passageScore_measurable i j k
  have h' : Measurable (fun x : WithBot ℕ => (↑(x.unbotD 0) : ℝ)) := measurable_from_top
  exact h'.comp h

theorem score_integrable (t : ℝ≥0) (i j : ℤ) :
    Integrable (fun ω => (↑((passageScore i j ω).unbotD 0) : ℝ)) (clocks t) := by
  apply (seed_integrable t i).mono' (measurable_score i j).aestronglyMeasurable
  filter_upwards [finite_depth t] with ω hd
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Nat.cast_le]
  cases h : passageScore i j ω using WithBot.recBotCoe with
  | bot => simp
  | coe k => exact (passageScore_eq.mp h).le_seed (hd i)

end KPZ
