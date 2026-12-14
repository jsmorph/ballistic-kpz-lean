module

public import KPZ.Barrier.Moments

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Calibration Response

variable {n i j : ℕ} {ω : Sample n} {P : Track} {D : Box} {x y : ℤ} {r : ℝ}

theorem Trip.leg (h : Trip D (fun i => ω i D) P) (hij : i ≤ j) (hj : j ≤ n) :
    ∃ k : ℕ, Leg (slab i j ω D) (P.site i) (P.site j) k ∧
      charge P i j = speed*span i j - k := by
  induction j,hij using Nat.le_induction with
  | base => exact ⟨0,Leg.wait _ _,by simp [charge,span]⟩
  | succ j hij ih =>
    obtain ⟨k,hk,he⟩ := ih (by omega)
    obtain ⟨l,hl,he'⟩ := h.2 ⟨j,hj⟩
    refine ⟨k+l,by rw [slab_succ hij hj];exact hk.append hl,?_⟩
    change P.cost (j+1) - P.cost j = speed-l at he'
    unfold charge span at *
    push_cast
    linarith

theorem Passage.score (h : Passage ω {x} {y} r) (hd : FiniteDepth (slab 0 n ω) x) :
    Q0 n x y (slab 0 n ω) ≤ r := by
  obtain ⟨D,P,hp,hx,hy,hl⟩ := h
  rw [Set.mem_singleton_iff] at hx hy
  obtain ⟨k,hk,he⟩ := hp.leg (Nat.zero_le n) le_rfl
  rw [hx,hy] at hk
  have hs := (Reversal.score_threshold (y := y) (k := k) hd).mpr ⟨D,hk⟩
  obtain ⟨l,hq,hkl⟩ := Intervals.score_above hs
  rw [Q0,score0_eq hq,NNReal.coe_natCast]
  rw [span,Nat.cast_zero,sub_zero] at he
  exact (sub_le_sub_left (Nat.cast_le.mpr hkl) _).trans
    (he.ge.trans (hl 0 n le_rfl (Nat.zero_le _) le_rfl))

theorem score_le_cost (hd : FiniteDepth (slab 0 n ω) x) :
    Q0 n x y (slab 0 n ω) ≤ cost {x} {y} ω := by
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := exists_between h
  have h₁ : Q0 n x y (slab 0 n ω) ≤ speed*n := by
    rw [Q0,NNReal.coe_natCast]
    exact sub_le_self _ (score0_nonneg _ _ _)
  exact hs'.not_ge ((passage_of_cost_lt hs (hs'.le.trans h₁)).score hd)

theorem mean_of_norm (h : NormBound (grid 1 n) (cost {x} {y}) 1 r) : B n (y-x) ≤ r := by
  have hm : MeasurePreserving (slab 0 n) (grid 1 n) (clocks n) := by
    simpa using (slab_law (Nat.zero_le n) le_rfl)
  rw [← Q0_mean,← integral_preserving hm (measurable_Q0 n x y)]
  apply le_trans _ h.bound
  rw [lpNorm_one_eq_integral_norm h.finite.aestronglyMeasurable]
  apply integral_mono_ae (hm.integrable_comp_of_integrable (Q0_integrable n x y))
    (h.finite.integrable le_rfl).norm
  filter_upwards [hm.quasiMeasurePreserving.ae (finite_depth n)] with ω hω
  exact (score_le_cost (hω x)).trans (Real.le_norm_self _)

theorem mean_of_success (h : 0 < loss (1/4)) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, (n:ℝ)^a ≤ r →
      ∀ y : ℤ, (grid 1 n).real {ω | ¬Passage ω {0} {y} r} ≤ q → B n y ≤ K*r := by
  obtain ⟨K,hK,ht⟩ := signed_barrier h le_rfl ENNReal.one_ne_top hq hq'
  refine ⟨K,hK,?_⟩
  intro a ha
  filter_upwards [ht _ ha] with n ht r hr y hf
  have hs : ({0} : Box) ⊆ band 0 ((n:ℝ)^2) := by simp
  have hb := ht r hr {0} {y} (Finset.singleton_nonempty _) hs (by simpa using hf)
  rw [Finset.coe_singleton] at hb
  simpa using mean_of_norm hb

end
end KPZ.Barrier
