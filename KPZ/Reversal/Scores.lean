module

public import KPZ.Reversal.Finite
public import KPZ.PointScore

@[expose] public section

namespace KPZ

open MeasureTheory Filter
open scoped NNReal ENNReal
noncomputable section

def prospectiveScore (i j : ℤ) (ω : Slice) : WithBot ℕ :=
  max (max (passageScore (i-1) j ω) (passageScore i j ω + 1)) (passageScore (i+1) j ω)

namespace Reversal

variable {ω : Slice} {r : History} {x y : ℤ} {k l : ℕ}

theorem score_threshold (hd : FiniteDepth ω x) :
    (k : WithBot ℕ) ≤ passageScore x y ω ↔ ∃ B, Leg (ω B) x y k := by
  rw [← fromSite_score hd]
  simp only [Target.arrived,leg_iff]

theorem leg_mono (h : Leg r x y k) (hl : l ≤ k) : Leg r x y l := by
  obtain ⟨w,p,e,s⟩ := h
  exact ⟨w,p,e,hl.trans s⟩

theorem bracket_entry (r : History) (x y : ℤ) (k : ℕ) :
    mul bracket (Leg r) x y k ↔
      (Leg r (x-1) y k ∨ Leg r x y (k-1)) ∨ Leg r (x+1) y k := by
  constructor
  · rintro ⟨z,a,b,ha,hb,he⟩
    rcases (step_iff _ _ _).mp ha with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · exact Or.inl (Or.inr (leg_mono hb (by omega)))
    · exact Or.inl (Or.inl (leg_mono hb (by omega)))
    · exact Or.inr (leg_mono hb (by omega))
  · rintro ((h|h)|h)
    · exact ⟨x-1,0,k,(step_iff _ _ _).mpr (by simp),h,by omega⟩
    · exact ⟨x,1,k-1,(step_iff _ _ _).mpr (by simp),h,by omega⟩
    · exact ⟨x+1,0,k,(step_iff _ _ _).mpr (by simp),h,by omega⟩

theorem one_more (k : ℕ) (a : WithBot ℕ) :
    (k : WithBot ℕ) ≤ a+1 ↔ ((k-1 : ℕ) : WithBot ℕ) ≤ a := by
  cases a using WithBot.recBotCoe with
  | bot => simp
  | coe n =>
    rw [← WithBot.coe_one, ← WithBot.coe_add]
    exact WithBot.coe_le_coe.trans ((Nat.sub_le_iff_le_add).symm.trans WithBot.coe_le_coe.symm)

theorem prospective_threshold (hd : ∀ i, FiniteDepth ω i) (x y : ℤ) (k : ℕ) :
    (k : WithBot ℕ) ≤ prospectiveScore x y ω ↔ ∃ B, mul bracket (Leg (ω B)) x y k := by
  rw [prospectiveScore,le_max_iff,le_max_iff,one_more,score_threshold (hd _),
    score_threshold (hd _),score_threshold (hd _)]
  simp only [bracket_entry,exists_or]

theorem threshold_ext {a b : WithBot ℕ} (h : ∀ k : ℕ, (k : WithBot ℕ) ≤ a ↔ (k : WithBot ℕ) ≤ b) :
    a = b := by
  apply le_antisymm
  · cases a using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe n => exact (h n).mp le_rfl
  · cases b using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe n => exact (h n).mpr le_rfl

end Reversal

theorem prospective_reversal {ω : Slice} (hd : ∀ i, FiniteDepth ω i)
    (hr : ∀ i, FiniteDepth (reverse ω) i) (x y : ℤ) :
    prospectiveScore x y ω = prospectiveScore y x (reverse ω) := by
  apply Reversal.threshold_ext
  intro k
  rw [Reversal.prospective_threshold hd,Reversal.prospective_threshold hr]
  apply exists_congr
  intro B
  rw [Reversal.finite_reversal]
  rfl

theorem score_reversal (t : ℝ≥0) :
    ∀ᵐ ω ∂clocks t, ∀ x y, prospectiveScore x y ω = prospectiveScore y x (reverse ω) := by
  filter_upwards [finite_depth t,(reverse_clocks t).quasiMeasurePreserving.ae (finite_depth t)]
    with ω hd hr
  exact prospective_reversal hd hr

theorem score_reversal_family {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {X : ι → Ω → Slice} {t : ι → ℝ≥0}
    (h : ∀ i, MeasurePreserving (X i) μ (clocks (t i))) :
    ∀ᵐ ω ∂μ, ∀ i x y, prospectiveScore x y (X i ω) = prospectiveScore y x (reverse (X i ω)) :=
  ae_all_iff.mpr fun i => (h i).quasiMeasurePreserving.ae (score_reversal _)

end
end KPZ
