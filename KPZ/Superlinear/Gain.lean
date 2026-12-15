module

public import KPZ.Superlinear.Savings

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

variable {k : ℕ} {s t : ℝ≥0} {a : ℝ} {x : ℤ} {ω ν : Slice} {X : Fin k → ℤ}

def denied (s : ℝ≥0) (p a : ℝ) (x : ℤ) : Set Slice :=
  (offer s 0 x (slope p*x + a/4))ᶜ

theorem measurable_denied (s : ℝ≥0) (p a : ℝ) (x : ℤ) : MeasurableSet (denied s p a x) :=
  (offer_measurable _ _ _ _).compl

theorem gain (hω : Consistent ω) (hν : Consistent ν) (hd : FiniteDepth (join (ω,ν)) 0)
    (h₁ : ω ∉ denied s p a x) (h₂ : ν ∈ offer t x x (-(3/4*a))) :
    join (ω,ν) ∉ failure (s+t) p a := by
  obtain ⟨D,k,hk,hr⟩ := not_not.mp h₁
  obtain ⟨E,l,hl,hb⟩ := h₂
  have h : Leg (join (ω,ν) (D ∪ E)) 0 x (k+l) :=
    (hk.mono (hω.sublist Finset.subset_union_left)).append
      (hl.mono (hν.sublist Finset.subset_union_right))
  obtain ⟨w,hw,hx,hs⟩ := h
  have ht := (hw.le_tiltBest (slope p)).trans (hd.le_tilted _ _)
  rw [endpoint_disp,zero_add] at hx
  rw [tiltScore,hx] at ht
  have hf := Nat.cast_le (α := ℝ) |>.mpr hs
  rw [Nat.cast_add] at hf
  change ¬ tilted (slope p) 0 (join (ω,ν)) < speed*(↑(s+t):ℝ)+a/2
  rw [NNReal.coe_add]
  linarith only [ht,hf,hr,hb]

theorem failure_bound (s t : ℝ≥0) (p a : ℝ) (X : Fin k → ℤ) :
    (clocks (s+t)).real (failure (s+t) p a) ≤ (clocks t).real (miss t a X) +
      ∑ j, (clocks s).real (denied s p a (X j)) := by
  let A := miss t a X
  let B := ⋃ j, denied s p a (X j)
  have hm : MeasurableSet B := MeasurableSet.iUnion fun _ => measurable_denied _ _ _ _
  have hj := join_clocks s t
  apply le_trans _ (add_le_add le_rfl (measureReal_iUnion_fintype_le (μ := clocks s)
    (fun j => denied s p a (X j))))
  rw [← hj.measureReal_preimage (measurable_failure _ _ _).nullMeasurableSet,
    ← (measurePreserving_snd (μ := clocks s)).measureReal_preimage
      (measurable_miss _ _ _).nullMeasurableSet,
    ← (measurePreserving_fst (ν := clocks t)).measureReal_preimage hm.nullMeasurableSet]
  apply le_trans _ (measureReal_union_le _ _)
  apply real_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (clocks_consistent s),
    Measure.quasiMeasurePreserving_snd.ae (clocks_consistent t),
    hj.quasiMeasurePreserving.ae (finite_depth _)] with z hω hν hd h
  apply or_iff_not_imp_right.mpr
  intro hn
  apply Set.mem_iInter.mpr
  intro j hv
  exact gain hω hν (hd 0) (fun hx => hn (Set.mem_iUnion.mpr ⟨j,hx⟩)) hv h

end
end KPZ.Superlinear
