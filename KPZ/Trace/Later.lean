module

public import KPZ.Trace.FromIntervals
public import KPZ.Panels.Excess
public import KPZ.Panels.LongPrice

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Filter Set Penalty Road Junction Hull Panels
open scoped NNReal Classical
noncomputable section

variable {f : Filter ℕ} {C : ℕ → Setup} {X : ℕ → Inputs → ℤ → ℤ}
  {W : ℕ → ℝ} {J P T d : ℕ} {M κ K : ℝ} {U : Ultrafilter ℕ}

structure Later (f : Filter ℕ) (C : ℕ → Setup) (X : ℕ → Inputs → ℤ → ℤ) (W : ℕ → ℝ) : Prop where
  narrow : Confined f C X W
  path : ∀ᶠ n in f, ∀ ω, steps (X n ω)
  price : ∀ ε > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n in f, ∀ᶠ N : ℕ in atTop,
    (inputs (C n).Λ).real {ω | ε*N < payment (C n) (X n ω) N ω} ≤ η

def Usable (f : Filter ℕ) (C : ℕ → Setup) (X : ℕ → Inputs → ℤ → ℤ) (B : ℕ → ℕ) :=
  ∀ η > (0:ℝ), ∀ᶠ n in f, ∀ᶠ N : ℕ in atTop,
    (inputs (C n).Λ).real {ω | ¬ Eligible (C n) (B n) 1 N ω (X n ω)} ≤ η

theorem Later.usable (h : Later f C X W) : ∃ B, Usable f C X B := by
  obtain ⟨H,_,hH⟩ := h.narrow
  refine ⟨fun n => ⌈H*W n⌉₊,fun η hη => ?_⟩
  filter_upwards [hH,h.path,h.price 1 zero_lt_one η hη] with n hn hx hp
  filter_upwards [hp] with N hN
  apply (measureReal_mono _ (measure_ne_top _ _)).trans hN
  intro ω hω
  simp only [mem_ofPred_eq]
  apply lt_of_not_ge
  intro h'
  refine hω ⟨hx ω,?_,h'⟩
  have hh := (hn.2 ω (layer (C n) 0)).trans (Nat.le_ceil _)
  change |(atRow (C n) (X n ω) 0:ℝ)| ≤ _ at hh
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  exact_mod_cast hh

theorem restricted {B : ℕ → ℕ} {Q : ℕ → ℕ → Inputs → (ℤ → ℤ) → Prop}
    (hu : Usable f C X B)
    (h : ∀ᶠ n in f, ∀ η > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ¬ ∀ Y, Eligible (C n) (B n) 1 N ω Y → Q n N ω Y} ≤ η) :
    ∀ η > (0:ℝ), ∀ᶠ n in f, ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ¬ Q n N ω (X n ω)} ≤ η := by
  intro η hη
  filter_upwards [hu _ (half_pos hη),h] with n hn hn'
  filter_upwards [hn,hn' _ (half_pos hη)] with N hN hN'
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hN hN').trans_eq (add_halves _)))
  intro ω hω
  by_cases he : Eligible (C n) (B n) 1 N ω (X n ω)
  · exact .inr fun hh => hω (hh _ he)
  exact .inl he

theorem Later.path_bounds (h : Later (U:Filter ℕ) C X W) (hs : Spacing J P)
    (hκ : 0 < κ) (hK : Supports (U:Filter ℕ) C P κ K) (d : ℕ) :
    ∃ D, PathBounds (U:Filter ℕ) C X d D := by
  obtain ⟨B,hB⟩ := h.usable
  obtain ⟨D,_,hD⟩ := length_bound hs hκ hK B 1 d
  exact ⟨D,restricted (Q := fun n N _ Y =>
    Lattice.Tour 0 (D*N) (cells (C n) Y N d) ∧ ∀ T, movement (C n) Y N T ≤ D*N) hB hD⟩

theorem Later.panel_excess (h : Later (U:Filter ℕ) C X W) (hs : Spacing J P)
    (M : ℝ) (hm : 0 ≤ M) (hv : ∀ x ∈ attainable (U:Filter ℕ) C P, |x.1| ≤ M) :
    PanelExcess (U:Filter ℕ) C X M := by
  obtain ⟨B,hB⟩ := h.usable
  intro ε hε
  filter_upwards [excess_bound hs hm hv B 1 hε] with T ht
  simpa only [not_le] using restricted
    (Q := fun n N _ Y => totalExcess (C n) Y M N T ≤ ε*N) hB ht

theorem Later.small_tail (h : Later (U:Filter ℕ) C X W) (hs : Spacing J P)
    (hκ : 0 < κ) (hK : Supports (U:Filter ℕ) C P κ K)
    (ht : 0 < T) (hn : NoSlow (U:Filter ℕ) C P X (fun n => (C n).saving P T) W) (d : ℕ) :
    SmallTail (U:Filter ℕ) (fun n => inputs (C n).Λ) (fun n => (C n).saving P T)
      (traced C X d) := by
  obtain ⟨_,hD⟩ := h.path_bounds hs hκ hK d
  exact hn.small_tail hs ht h.narrow hD (h.panel_excess hs)

end
end KPZ.Trace
