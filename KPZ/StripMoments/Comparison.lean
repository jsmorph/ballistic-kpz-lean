module

public import KPZ.Barrier.Continuous.Compression

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Set

variable {τ t : ℝ≥0} {n m L : ℕ} {R c e a p q r s : ℝ} {D B : Box}
  {Z : Zone} {ω ν : Sample n} {S U : Set ℤ}

private theorem transfer (hω : Coherent ω) (hν : Coherent ν)
    (hd : Z.domain ⊆ B) (he : ∀ i, ω i B = ν i B)
    (hg : Uniform Z L e c ω ∧ Local Z ω) : Uniform Z L e c ν ∧ Local Z ν := by
  have eq (i : Fin n) (D : Box) (hD : D ⊆ Z.domain) : ω i D = ν i D := by
    rw [← hω i D B (hD.trans hd), ← hν i D B (hD.trans hd), he]
  have iff (i j : ℕ) (P : Track) : Walk Z ω i j P ↔ Walk Z ν i j P := by
    have step (k : Fin n) (x : ℤ) : ω k (Z.cells x) = ν k (Z.cells x) :=
      eq k _ Finset.inter_subset_left
    exact ⟨fun h => h.transfer fun _ _ _ _ => step _ _,
      fun h => h.transfer fun _ _ _ _ => (step _ _).symm⟩
  constructor
  · intro i j hij hj hL
    have h := hg.1 i j hij hj hL
    refine ⟨fun P hp => h.lower P ((iff i j P).mpr hp),
      fun P hp => h.short P ((iff i j P).mpr hp),
      fun P hp => h.far P ((iff i j P).mpr hp),
      fun P hp => h.near P ((iff i j P).mpr hp),?_⟩
    intro x hx y hy ht hs
    obtain ⟨P,hp,hu⟩ := h.upper x hx y hy ht hs
    exact ⟨P,(iff i j P).mp hp,hu⟩
  intro i x hx
  rw [← eq i _ (Finset.Subset.refl _)]
  exact hg.2 i x hx

theorem comparison (hR : 0 ≤ R) (hn : 1 ≤ n) (hτ : τ ≤ 1)
    (h : (n:ℝ) ≤ n*(τ:ℝ)+1) (hd : Z.domain ⊆ region R n) (L : ℕ) (e c : ℝ) :
    (grid τ n).real {ω | ¬(Uniform Z L e c ω ∧ Local Z ω)} ^ 2 ≤
      exp (budget R) * (grid 1 n).real {ω | ¬(Uniform Z L e c ω ∧ Local Z ω)} := by
  let D := fun _ : Fin n => region R n
  let obs := fun ω : Sample n => fun i => ω i (D i)
  let G := {ω : Sample n | Uniform Z L e c ω ∧ Local Z ω}
  let F := obs '' {ω | Coherent ω ∧ ω ∉ G}
  have law (u : ℝ≥0) : (grid u n).real (obs ⁻¹' F) =
      (Compression.law D (fun _ => u)).real F :=
    (grid_boxes u D).measureReal_preimage (Set.to_countable F).measurableSet.nullMeasurableSet
  have he (u : ℝ≥0) : (grid u n).real Gᶜ = (Compression.law D (fun _ => u)).real F := by
    rw [← law]
    apply measureReal_congr
    filter_upwards [coherent_ae u n] with ω hω
    change ω ∉ G ↔ obs ω ∈ F
    constructor
    · intro h
      exact ⟨ω,⟨hω,h⟩,rfl⟩
    rintro ⟨ν,⟨hν,hg⟩,he⟩ hw
    exact hg (transfer hω hν hd (congrFun he.symm) hw)
  change (grid τ n).real Gᶜ ^ 2 ≤ exp (budget R) * (grid 1 n).real Gᶜ
  rw [he,he]
  refine (Compression.comparison D (fun _ => τ)
    (t := fun _ => 1) (fun _ => zero_lt_one) F).trans ?_
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (region_bound hR hn hτ h)) measureReal_nonneg

end

end KPZ.Barrier.RealTime
