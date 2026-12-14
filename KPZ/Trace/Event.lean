module

public import KPZ.Trace.Probability

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Real Set Penalty KPZ.Lattice Filter Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Point → Ω → ℝ} {A r R : ℕ} {H δ M : ℝ}

open Savings
open scoped NNReal

variable {B C F U W G d η τ : ℝ} {D K N b k : ℕ} {a : ℝ≥0}

variable {w : Ω → List Point} {S : Finset Point} {g : Signs k → ℝ → ℝ}

def bandEvent (Z : Point → Ω → ℝ) (w : Ω → List Point)
    (D b A r N : ℕ) (d : ℝ) : Set Ω :=
  {ω | Valid 0 (D*N) b (w ω) ∧ d*N/2 ≤
    ((w ω).map (fun y => band A (2*r) (Z y ω))).sum}

omit [IsProbabilityMeasure μ] in
theorem band_zero_prob (μ : Measure Ω) (Z : Point → Ω → ℝ) (w : Ω → List Point)
    (D b A : ℕ) (hd : 0 < d) (hn : 0 < N) :
    μ.real (bandEvent Z w D b A 0 N d) = 0 := by
  have he : bandEvent Z w D b A 0 N d = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ω ⟨_,hx⟩
    simp only [band_zero,List.map_const',List.sum_replicate,nsmul_zero] at hx
    exact (by positivity : 0 < d*N/2).not_ge hx
  rw [he,measureReal_empty]

theorem band_prob
    (hs : μ.real {ω | d*N/2 ≤ signedMax Z A r g τ ((N:ℝ)/F^2) (2*N) 0 0 (D*N) b ω} ≤ η/4)
    (hc : μ.real {ω | ¬∃ σ, Cover (coords true (g σ)) τ 0 ((N:ℝ)/F^2) (2*N)
      (w ω).toFinset} ≤ η/4) :
    μ.real (bandEvent Z w D b A r N d) ≤ η/2 := by
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add hc hs).trans_eq (by ring)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨hw,hb⟩
  by_cases h : ∃ σ, Cover (coords true (g σ)) τ 0 ((N:ℝ)/F^2) (2*N) (w ω).toFinset
  · obtain ⟨σ,hσ⟩ := h
    apply Or.inr
    change d*N/2 ≤ signedMax _ _ _ _ _ _ _ _ _ _ _ ω
    rw [signedMax,Finset.sup'_apply]
    apply le_trans _ (Finset.le_sup' _ (Finset.mem_univ σ))
    exact hb.trans (le_swept hw hσ (fun _ => band_nonneg (Nat.cast_nonneg _) _ _))
  exact Or.inl h

theorem trace_prob
    (hv : μ.real {ω | ¬ (Valid 0 (D*N) b (w ω) ∧ (w ω).toFinset ⊆ S)} ≤ η/4)
    (he : μ.real {ω | d*N/2 ≤ errorCost Z A r H S 0 (D*N) b ω} ≤ η/4)
    (hb : μ.real (bandEvent Z w D b A r N d) ≤ η/2)
    (hH : 0 < H) {x : ℝ} (hx : (A:ℝ) ≤ x) :
    μ.real {ω | d*N < ((w ω).map (fun y => high x (Z y ω))).sum} ≤ η := by
  have hp := (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hv he)) hb).trans_eq (by ring))
  apply le_trans _ hp
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  by_cases h : Valid 0 (D*N) b (w ω) ∧ (w ω).toFinset ⊆ S
  · by_cases he' : d*N/2 ≤ errorCost Z A r H S 0 (D*N) b ω
    · exact Or.inl (Or.inr he')
    refine Or.inr ⟨h.1,?_⟩
    have hl := list_split (Z := Z) h.1 h.2 hH A r ω
    have hm (y : Point) (_ : y ∈ w ω) : high x (Z y ω) ≤ high A (Z y ω) := by
      have := Nat.cast_nonneg (α := ℝ) A
      unfold high
      split_ifs <;> linarith
    have hh := lt_of_lt_of_le (show d*N < _ from hω) ((List.sum_le_sum hm).trans hl)
    unfold errorCost at he'
    linarith only [he',hh]
  exact Or.inl (.inl h)

end
end KPZ.Trace
