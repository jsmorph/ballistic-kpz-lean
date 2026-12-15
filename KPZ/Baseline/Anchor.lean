module

public import KPZ.Baseline.Interval
public import KPZ.HeightMoments.Ledger

@[expose] public section

namespace KPZ.Baseline

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Fields Comparison.Shape Comparison.Endpoint Comparison.Motion Avoidance HeightMoments

variable {t r : ℝ≥0} {x : ℤ} {k : ℕ} {h u : ℝ}

def Anchor (t : ℝ≥0) (x : ℤ) (k : ℕ) : Prop :=
  (t:ℝ) ≤ mu x k ∧ ∀ l : ℕ, l < k → mu x l < t

theorem anchor (t : ℝ≥0) (x : ℤ) : ∃ k, Anchor t x k := by
  have he : ∃ k : ℕ, (t:ℝ) ≤ mu x k := by
    obtain ⟨k,hk⟩ := exists_nat_gt ((t:ℝ)*speed)
    exact ⟨k,((le_div_iff₀ speed_pos).mpr hk.le).trans
      ((shape_lower_y x (Nat.cast_nonneg _)).trans (sub_nonneg.mp (mean_shape x k).1))⟩
  exact ⟨Nat.find he,Nat.find_spec he,fun _ hl => not_le.mp (Nat.find_min he hl)⟩

def observed (t : ℝ≥0) (x : ℤ) (ρ : Timeline) := score0 0 x (ρ (0,t))

theorem Anchor.early (ha : Anchor t x k) (hh : 0 < h) (hr : (r:ℝ)+h = t) :
    Except process (exp (-(h^2)/(4*(t+h)))) fun ρ => observed r x ρ ≤ k := by
  have ht : Except (clocks r) (exp (-(h^2)/(4*(t+h))))
      (fun ω => ¬(point x k).arrived ω) := by
    simp only [Comparison.Endpoint.Except,not_not]
    rw [← hr,show (r:ℝ)+h+h=r+2*h by ring]
    exact point_early r x k hh (hr.le.trans ha.1)
  apply (ht.pull (initial_law r)).imp
  intro ρ hρ
  unfold observed
  cases he : passageScore 0 x (ρ (0,r)) using WithBot.recBotCoe with
  | bot => simp [score0,he]
  | coe l =>
    rw [score0_eq he]
    exact Nat.cast_le.mpr (le_of_not_ge fun hl => hρ (score_at_origin.mp
      (fromSite_mono hl (passageScore_eq.mp he).1)))

theorem Anchor.late (ha : Anchor t x k) (hh : 0 < h) (hr : (t:ℝ)+h = r) :
    Except process (exp (-(h^2)/(4*r))) fun ρ => (k:ℝ) ≤ observed r x ρ + 1 := by
  cases k with
  | zero =>
    exact (Except.of_ae (μ := process) (P := fun ρ => ((0:ℕ):ℝ) ≤ observed r x ρ + 1)
      (Eventually.of_forall fun ρ => by
        rw [Nat.cast_zero];exact add_nonneg (score0_nonneg _ _ _) zero_le_one)).mono (exp_pos _).le
  | succ l =>
    have ht : Except (clocks r) (exp (-(h^2)/(4*r))) (fun ω => (point x l).arrived ω) :=
      point_late r x l hh (by linarith only [hr,ha.2 l (Nat.lt_succ_self _)])
    apply (ht.pull (initial_law r)).eventually
    filter_upwards [(initial_law r).quasiMeasurePreserving.ae (finite_depth r)] with ρ hd hρ
    obtain ⟨n,hn,hl⟩ := score_above ((point_score (hd 0)).mp hρ)
    unfold observed
    rw [score0_eq hn,Nat.cast_succ]
    exact add_le_add (Nat.cast_le.mpr hl) le_rfl

end
end KPZ.Baseline
