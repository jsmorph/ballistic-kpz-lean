module

public import KPZ.Barrier.PanelProbability

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Calibration

def error (n m : ℕ) (Z : Zone) := ((n:ℝ)+1)^2 * Z.domain.card * exception m

theorem uniform_prob (h : 0 < loss (1/4)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ m : ℕ in atTop, ∀ (n L : ℕ) (Z : Zone) (l u : ℤ),
      Z.domain = Finset.Icc l u → l+↑(30*m:ℕ) ≤ u-↑(30*m:ℕ) →
      (L:ℝ) ≤ (m:ℝ)^(1.245:ℝ) → Parameters Z m L ((m:ℝ)^(3/4:ℝ)) c →
      (grid 1 n).real {ω | ¬(Uniform Z L (10000*m) (c/100) ω ∧ Local Z ω)} ≤ error n m Z := by
  obtain ⟨c,hc,hc',hp⟩ := panel_bound h
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hp] with m hp n L Z l u hz hw hl a
  let I := Finset.range (n+1)
  let F (i j : ℕ) (x : ℤ) : Set (Sample n) :=
    {ω | i ≤ j ∧ j ≤ n ∧ j ≤ i+L ∧
      ¬Panel m ((m:ℝ)^(3/4:ℝ)) c (j-i:ℕ) x (slab i j ω)}
  have h₁ (i j : ℕ) (x : ℤ) : (grid 1 n).real (F i j x) ≤ exception m := by
    by_cases ht : i ≤ j ∧ j ≤ n ∧ j ≤ i+L
    · have hL : (↑((j-i:ℕ):ℝ≥0):ℝ) ≤ L := by
        rw [NNReal.coe_natCast,Nat.cast_le]; omega
      apply le_trans _ ((pull_bound (slab_law ht.1 ht.2.1) _).trans (hp _ (hL.trans hl) x))
      exact measureReal_mono (fun _ h' => h'.2.2.2) (measure_ne_top _ _)
    have hh : F i j x = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h' => ht ⟨h'.1,h'.2.1,h'.2.2.1⟩
    rw [hh,measureReal_empty]
    exact exception_nonneg _
  have h₂ (i j : ℕ) : (grid 1 n).real (⋃ x ∈ Z.domain, F i j x) ≤
      Z.domain.card * exception m := by
    apply (measureReal_biUnion_finset_le _ _).trans
    exact (Finset.sum_le_sum (fun x _ => h₁ i j x)).trans (by simp)
  have h₃ (i : ℕ) : (grid 1 n).real (⋃ j ∈ I, ⋃ x ∈ Z.domain, F i j x) ≤
      (n+1:ℝ)*(Z.domain.card * exception m) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    exact (Finset.sum_le_sum (fun j _ => h₂ i j)).trans (by simp [I])
  apply le_trans (b := (grid 1 n).real (⋃ i ∈ I, ⋃ j ∈ I, ⋃ x ∈ Z.domain, F i j x))
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [coherent_ae 1 n] with ω hω hn
    by_contra hh
    apply hn
    suffices h : Panels Z m L ((m:ℝ)^(3/4:ℝ)) c ω from ⟨h.uniform a hz hw,h.departure a⟩
    refine ⟨hω,?_⟩
    intro i j hij hj hL x hx
    by_contra hf
    apply hh
    simp only [Set.mem_iUnion,exists_prop,I,Finset.mem_range]
    exact ⟨i,by omega,j,by omega,x,hx,hij,hj,hL,hf⟩
  apply (measureReal_biUnion_finset_le _ _).trans
  refine (Finset.sum_le_sum (fun i _ => h₃ i)).trans ?_
  simp only [I,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,error]
  exact le_of_eq (by ring)

end
end KPZ.Barrier
