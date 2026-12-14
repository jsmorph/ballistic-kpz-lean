module

public import KPZ.TrialGain

@[expose] public section

namespace KPZ

open MeasureTheory Filter Real
open scoped NNReal
noncomputable section

variable {s n D : ℕ} {b m R η ε r : ℝ} {τ : ℝ≥0}

theorem trial_inequality (hb : |b| < 1) (hm : m ∈ Set.Icc (slopePlus b) (slopeMinus b))
    (hs : 0 < s) (he : 0 < ε) (hη : 0 < η)
    {a : ℕ → ℕ} {x : ℕ → ℤ} (ha : Monotone a) (ht : ∀ j < s, a j+n ≤ D)
    (hd : Pairwise (fun i j =>
      2*(R*s) < |((x i : ℝ)-b*τ*a i) - ((x j : ℝ)-b*τ*a j)|))
    (hf : ∀ j, (clocks (a j*τ)).real (approachFailure b m R η s j (a j) (x j) τ)
        ≤ 6/(s:ℝ)^6)
    (hp : 1 - stripProb τ n 0 (b*τ) (R*s)
      (fastSet 0 (b*τ) (R*s) (-m) ((profile b - m*b)*(n*(τ:ℝ)) + ε*s) n) ≤ r) :
    ε*s/2 ≤ (tiltSpeed (-m)*(D*(τ:ℝ)) + ε*s) * (r^s + s*(6/(s:ℝ)^6)) +
      ∑ j ∈ Finset.range s, η*(j+1:ℝ)*s * r^j := by
  obtain ⟨H,hH⟩ := regular_horizon (-m) τ D (show 0 < ε*s/2 by positivity)
  let A := fastSet 0 (b*τ) (R*s) (-m) ((profile b-m*b)*(n*(τ:ℝ)) + ε*s) n
  let S : ℕ → Set (Fin H → Slice) := missed (b*τ) (R*s) n a x A
  let E := fun j => (collapse ∘ (part (H := H) 0 (a j))) ⁻¹'
    approachFailure b m R η s j (a j) (x j) τ
  have hB := tiltSpeed_nonneg (-m)
  apply hH.bound S E (fun j => a j+n) (fun j => η*(j+1:ℝ)*s) s
    (missed_zero _ _ _ _ _ _) (fun j => missed_mono) (missed_measurable _ _ _ _ _ _)
  · intro j hj
    exact ⟨ht _ hj,(known_missed (fun i hi =>
      Nat.add_le_add_right (ha (Nat.le_of_lt hi)) _)).diff
      (known_missed (fun i hi => Nat.add_le_add_right (ha (Nat.le_of_lt_succ hi)) _))⟩
  · exact known_missed ht
  · intro j hj
    have heq : (grid τ H).real (S j) =
        (1-stripProb τ n 0 (b*τ) (R*s) A)^j := by
      simpa only [Finset.card_range,S,missed] using trial_misses τ n H (b*τ) (R*s) A
        (Finset.range j) a x hd (fun i hi =>
          (ht i ((Finset.mem_range.mp hi).trans_le hj)).trans hH.1)
    rw [heq]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (measureReal_le_one (μ := grid τ n))) hp j
  · intro j hj
    have h := ((collapse_grid τ (a j)).comp
      (part_grid τ (show 0+a j ≤ H by have := ht j hj; have := hH.1; omega)))
    have hE := measurable_approachFailure b m R η s j (a j) (x j) τ
    exact ⟨hE.preimage h.measurable,
      (h.measureReal_preimage hE.nullMeasurableSet).le.trans (hf j)⟩
  · intro j; positivity
  · positivity
  · linarith
  · intro j hj
    have ht' := (ht _ hj).trans hH.1
    have h := (collapse_grid τ (a j+n)).comp
      (part_grid τ (show 0+(a j+n) ≤ H by omega))
    filter_upwards [grid_consistent τ H,h.quasiMeasurePreserving.ae (finite_depth _)] with ω hc hω
    intro h₁ h₂
    rw [tiltSpeed_support hb hm,show 2*(ε*s/2) = ε*s by ring]
    exact trial_gain ht' hc (hω 0) (first_trial h₁) h₂

end
end KPZ
