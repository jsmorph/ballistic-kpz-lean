module

public import KPZ.Comparison.Shape.Grid

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {N l m : ℕ} {n : ℝ≥0} {a d e u : ℝ}
  {S : Set ℝ} {f g : ℝ} {o : ℤ}

def withGrid (S : Set ℝ) : Set ℝ := S ∪ Set.range (fun p : ℕ×ℤ => atGrid p.1 p.2)

theorem sub_grid : S ⊆ withGrid S := Set.subset_union_left

theorem mem_grid (l : ℕ) (i : ℤ) : atGrid l i ∈ withGrid S := .inr ⟨(l,i),rfl⟩

theorem grid_countable (hS : S.Countable) : (withGrid S).Countable := hS.union (Set.countable_range _)

structure Coherent (S : Set ℝ) (ρ : Timeline) : Prop where
  wait : ∀ {a d}, a ∈ S → d ∈ S → ∀ i, reaches false (ρ (a,d)) i i
  join : ∀ {a d e}, a ∈ S → d ∈ S → e ∈ S → a ≤ d → d ≤ e →
    Pasting false (ρ (a,d)) (ρ (d,e)) (ρ (a,e))

theorem coherent (hS : S.Countable) : ∀ᵐ ρ ∂process, Coherent S ρ := by
  have hw : ∀ᵐ ρ ∂process, ∀ a ∈ S, ∀ d ∈ S, ∀ i, reaches false (ρ (a,d)) i i := by
    refine (ae_ball_iff hS).mpr fun a _ => (ae_ball_iff hS).mpr fun d _ => ?_
    filter_upwards [(clock_law a d).quasiMeasurePreserving.ae (finite_depth _)] with ρ hd i
    obtain ⟨k,hk,_⟩ := score_above ((Reversal.score_threshold (hd i)).mpr ⟨∅,Leg.wait _ i⟩)
    simp [reaches,scoreAt,hk]
  have hj : ∀ᵐ ρ ∂process, ∀ a ∈ S, ∀ d ∈ S, ∀ e ∈ S, a ≤ d → d ≤ e →
      Pasting false (ρ (a,d)) (ρ (d,e)) (ρ (a,e)) := by
    refine (ae_ball_iff hS).mpr fun a _ => (ae_ball_iff hS).mpr fun d _ =>
      (ae_ball_iff hS).mpr fun e _ => ae_all_iff.mpr fun ha => ae_all_iff.mpr (pasting ha)
  filter_upwards [hw,hj] with ρ hw hj
  exact ⟨fun ha hd => hw _ ha _ hd,fun ha hd he => hj _ ha _ hd _ he⟩

theorem Coherent.combine (h : Coherent S ρ) (ha : a ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (h₁ : a ≤ d) (h₂ : d ≤ e) (hi : reaches false (ρ (a,d)) i j)
    (hj : reaches false (ρ (d,e)) j k) :
    reaches false (ρ (a,e)) i k ∧
      passage a e i k ρ ≤ passage a d i j ρ + passage d e j k ρ :=
  (h.join ha hd he h₁ h₂).combine hi hj (duration_add h₁ h₂).symm

theorem Coherent.split (h : Coherent S ρ) (ha : a ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (h₁ : a ≤ d) (h₂ : d ≤ e) (hi : reaches false (ρ (a,e)) i k) :
    ∃ j, reaches false (ρ (a,d)) i j ∧ reaches false (ρ (d,e)) j k ∧
      passage a e i k ρ = passage a d i j ρ + passage d e j k ρ :=
  (h.join ha hd he h₁ h₂).cut hi (duration_add h₁ h₂).symm

theorem Coherent.vertical (h : Coherent S ρ) (ha : a ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (h₁ : a ≤ d) (h₂ : d ≤ e) (i : ℤ) :
    passage a e i i ρ ≤ passage a d i i ρ + passage d e i i ρ :=
  (h.combine ha hd he h₁ h₂ (h.wait ha hd i) (h.wait hd he i)).2

theorem Coherent.extend (h : Coherent S ρ) (ha : a ∈ S) (hd : d ∈ S)
    (he : e ∈ S) (hf : f ∈ S) (h₁ : a ≤ d) (h₂ : d ≤ e) (h₃ : e ≤ f)
    (hi : reaches false (ρ (d,e)) i j) :
    reaches false (ρ (a,f)) i j ∧
      passage a f i j ρ ≤ passage d e i j ρ + passage a d i i ρ + passage e f j j ρ := by
  obtain ⟨hh,hb⟩ := h.combine ha hd he h₁ h₂ (h.wait ha hd i) hi
  obtain ⟨hh',hb'⟩ := h.combine ha he hf (h₁.trans h₂) h₃ hh (h.wait he hf j)
  exact ⟨hh',by linarith⟩

theorem passage_le (ha : a ≤ d) (i j : ℤ) (ρ : Timeline) :
    passage a d i j ρ ≤ speed*(d-a) := by
  rw [← span ha]
  exact cost_upper false (duration a d) (ρ (a,d)) i j

end
end KPZ.Comparison.Shape
