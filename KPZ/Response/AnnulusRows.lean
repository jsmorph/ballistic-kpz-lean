module

public import KPZ.Response.AnnulusMajorant
public import KPZ.Response.ShellFrequency

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open KPZ.Response.Trials
open scoped Classical

variable {D M : ℕ} {s : Fin D → Set Tile} {d : Fin D → Fin M → ℤ}
  {E : Fin D → Fin M → Set Input} {k : ℝ}

def burden (E : Fin D → Fin M → Set Input) (y : Input) :=
  ∑ i, total (E i) y

def heavy (E : Fin D → Fin M → Set Input) (b : ℕ) :=
  {y | M ≤ b * burden E y}

theorem heavy_mono {F : Fin D → Fin M → Set Input} (h : ∀ i j, E i j ⊆ F i j) (b : ℕ) :
    heavy E b ⊆ heavy F b := by
  intro y hy
  exact (show M ≤ b * burden E y from hy).trans (Nat.mul_le_mul_left b
    (Finset.sum_le_sum fun i _ => Finset.card_le_card (Finset.monotone_filter_right _ fun j _ =>
      h i j (a := y))))

private theorem heavy_bound (hk : 0 < k) (hd : ∀ i, Function.Injective (d i))
    (hs : Pairwise fun i j => Disjoint (s i) (s j))
    (hl : ∀ i j, Depends (s i) (E i j))
    (hm : ∀ i j, MeasurableSet (E i j))
    (hp : ∀ i j, law.real (E i j) ≤ Shell.share (d i j) / Shell.fee k (d i j))
    (b : ℕ) (hb : 0 < b) :
    law.real (heavy E b) ≤ exp ((D:ℝ)-k*M/b) := by
  have hμ : MeasurePreserving Prod.fst freshLaw law := measurePreserving_fst
  let A := fun i j => (Prod.fst : Pair → Input) ⁻¹' E i j
  let f := fun i u => k * total (A i) u
  have hA (i j) : MeasurableSet (A i j) := (hm i j).preimage measurable_fst
  have hf (i) : Local (s i) (f i) := by
    intro u v hu _
    apply congrArg (fun m : ℕ => k*m)
    unfold total
    congr 1
    exact Finset.filter_congr fun j _ => hl i j hu
  have hf' (i) : Measurable (f i) := measurable_const.mul
    ((measurable_of_countable (fun m : ℕ => (m:ℝ))).comp (measurable_total (hA i)))
  have hB (i u) : f i u ≤ k*M := by
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hk.le
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have ha (i j) : freshLaw.real (A i j) ≤ Shell.share (d i j) / Shell.fee k (d i j) :=
    (hμ.measureReal_preimage (hm i j).nullMeasurableSet).trans_le (hp i j)
  have ht := local_sum_tail hs hf hf' hB
    (fun i => Shell.moment (hd i) hk (hA i) (ha i)) (k*M/b)
  rw [Fintype.card_fin] at ht
  have hh : MeasurableSet (heavy E b) := measurableSet_le measurable_const
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_total (hm i)))
  rw [← hμ.measureReal_preimage hh.nullMeasurableSet]
  refine (measureReal_mono ?_).trans ht
  intro u hu
  have h₁ : M ≤ b * ∑ i, total (A i) u := hu
  have h₂ : (M:ℝ) ≤ b * ∑ i, (total (A i) u:ℝ) := by exact_mod_cast h₁
  change k*M/b ≤ ∑ i, k * total (A i) u
  rw [← Finset.mul_sum,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₂ hk.le]

theorem row_bound (hk : 0 < k) (hd : ∀ i, Function.Injective (d i))
    (hs : Pairwise fun i j => Disjoint (s i) (s j))
    (hl : ∀ i j, Depends (s i) (E i j))
    (hp : ∀ i j, law.real (E i j) ≤ Shell.share (d i j) / Shell.fee k (d i j))
    (b : ℕ) (hb : 0 < b) :
    law.real (heavy E b) ≤ exp ((D:ℝ)-k*M/b) := by
  choose F hf hm hl' he using fun i j => (hl i j).cover
  exact (measureReal_mono (heavy_mono hf b)).trans (heavy_bound hk hd hs hl' hm
    (fun i j => by rw [measureReal_def,he]; exact hp i j) b hb)

end Annulus

end Coordinates

end Response

end
end KPZ
