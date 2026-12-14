module

public import KPZ.Entropy.Total

@[expose] public section

namespace KPZ.Savings

open Penalty Comparison Junction KPZ.Lattice Entropy MeasureTheory ProbabilityTheory
noncomputable section

open scoped NNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {A B C M : ℝ} {s : Finset ι}

variable {F τ u v : ℝ} {H : ℝ≥0} {R : ℕ} {g : ι → ℝ → ℝ}

def sweep (Z : Point → Ω → ℝ) (A : ℝ) (c : Bool) (g : ι → ℝ → ℝ) (τ : ℝ)
    (p : ι → Corner) (u v : ℝ) (z : Point) (L b : ℕ) (j : ι) (ω : Ω) :=
  swept (coords c (g j)) τ (p j) u v z L b (fun y => Lattice.high A (Z y ω))

theorem compression_choices (h : ∀ i : Junction.Class R, Grid μ (grid Z i) B C M)
    (hm : ∀ y, Measurable (Z y)) (hn : ∀ y ω, 0 ≤ Z y ω) (hB : 0 < B)
    (hs : s.Nonempty) (hF : 1 ≤ F) (hτ : 0 ≤ τ) (hg : ∀ j ∈ s, LipschitzWith H (g j))
    (hA : 0 < A) (hu : 0 ≤ u) (hv : 0 ≤ v) (c : Bool) (p : ι → Corner) (z : Point) (L b : ℕ) :
    Integrable (s.sup' hs (sweep Z A c g τ p u v z L b)) μ ∧
    (∫ ω, s.sup' hs (sweep Z A c g τ p u v z L b) ω ∂μ) ≤
      leading R b C * (F*u+v/F) + lowerOrder R b ⌊F⌋₊ τ H C M * (1+(L+1)/A) +
      factor R b * (B * Real.log s.card) := by
  have hd := Nat.floor_pos.mpr hF
  let e (j : ι) (i : Junction.Class R) := perm hd i c (g j)
  let x (j : ι) := corner (project R ⌊F⌋₊ (p j))
  let d := clearance ⌊F⌋₊ τ H
  let n := extent ⌊F⌋₊ τ u v
  have hh : s.sup' hs (sweep Z A c g τ p u v z L b) ≤ bestTotal Z R b L d A z hs e x n := by
    apply Finset.sup'_le
    intro j hj ω
    exact (swept_total R hd hτ (hg j hj) hA hu hv c (p j) z L b ω (Z := Z)
      (fun _ => hn _ _)).trans (le_bestTotal (e := e) (x := x) hs hj ω)
  have hi := integrable_sup hs (Z := sweep Z A c g τ p u v z L b) (μ := μ)
    (fun j hj => (compression_mean R h hm hn hF hτ (hg j hj) hA hu hv c (p j) z L b).1)
  obtain ⟨ht,he⟩ := bestTotal_mean h hA hB b d z L hs e x n
  exact ⟨hi,(integral_mono hi ht hh).trans (he.trans (add_le_add_left
    (total_bound R b L H M (h (0,0)).positive.le hF hτ hA hu hv) _))⟩

end
end KPZ.Savings
