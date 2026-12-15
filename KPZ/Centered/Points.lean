module

public import KPZ.Centered.Uniform

@[expose] public section

namespace KPZ.Centered

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Fields Real

variable {t : ℝ≥0} {A C E D p u v : ℝ} {W : ℤ → ℝ}

theorem points_card (M : Mesh t D C) : ((Points M).card:ℝ) ≤ 2*M.I.card := by
  have hh : (Points M).card ≤ (M.I.card:ℕ)*2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => (Finset.card_insert_le _ _).trans (by simp))
  rw [mul_comm]
  exact_mod_cast hh

private theorem small_cell {m : ℕ} (hm : m ≤ cellSize t) (j : ℤ) (e : ℝ) :
    (clocks t).real {ω | ¬SmallOn (fun x y => Q0 t x y ω) (cell m j) e} ≤
      (clocks t).real {ω | ¬Central t e ω} := by
  let z := j * (m : ℤ)
  have h (x : ℤ) (hx : x ∈ cell m j) : x-z ∈ Finset.Icc (0 : ℤ) (2 * cellSize t) := by
    rw [Finset.mem_Icc]
    rw [cell,Finset.mem_Ico] at hx
    unfold z
    omega
  apply le_trans _ ((relabel_clocks (Equiv.addRight z) t).measureReal_preimage
    (central_measurable t e).compl.nullMeasurableSet).le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω hh
  apply hω
  intro x hx y hy
  have he := hh _ (h x hx) _ (h y hy)
  rwa [Q0_shift,sub_add_cancel,sub_add_cancel] at he

theorem Concentration.shift (h : Concentration t A p W) (hu : 1 ≤ u) (x y : ℤ)
    (hxy : |(y:ℝ)-x| ≤ t/2) :
    (clocks t).real {ω | A*u^p*W (y-x) < |Q0 t x y ω - B t (y-x)|} ≤
      10*exp (-u) := by
  have hh := h u hu (y-x) (by rwa [Int.cast_sub])
  have hm : MeasurableSet {ω | A*u^p*W (y-x) < |Q0 t 0 (y-x) ω - B t (y-x)|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((measurable_Q0 _ _ _).sub measurable_const))
  rw [← (relabel_clocks (Equiv.addRight x) t).measureReal_preimage hm.nullMeasurableSet] at hh
  apply le_trans _ hh
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  simpa only [Set.mem_preimage,Set.mem_ofPred_eq,Q0_shift,sub_add_cancel,zero_add] using hω

private theorem failure_pair (h : Concentration t A p W) (hu : 1 ≤ u)
    (ht : 0 < t) (he : u ≤ reachRate (1/2)*t) (x y : ℤ) :
    (clocks t).real {ω | ¬(|(y:ℝ)-x| ≤ t/2 → Controlled t x y (A*u^p) ω W)} ≤
      11*exp (-u) := by
  by_cases hxy : |(y:ℝ)-x| ≤ t/2
  case neg =>
    simp only [hxy,false_implies,not_true_eq_false,Set.ofPred_false,measureReal_empty]
    positivity
  have hh := inaccessible_le ht (by norm_num : (1/2:ℝ)<1)
    (i := x) (j := y) (by linarith)
  apply le_trans _ ((measureReal_union_le _ _).trans ((add_le_add (h.shift hu x y hxy)
    hh).trans ?_))
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hw
    by_contra hf
    exact hw (fun _ => ⟨(not_or.mp hf).2,le_of_not_gt (not_or.mp hf).1⟩)
  rw [neg_mul]
  linarith only [exp_monotone (neg_le_neg he)]

private theorem sum_bad {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (I : Box) (E : ℤ → Set X) {p : ℝ} (h : ∀ i, μ.real (E i) ≤ p) :
    μ.real (⋃ i ∈ I, E i) ≤ (I.card:ℝ) * p := by
  apply (measureReal_biUnion_finset_le I E).trans
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp)

theorem Mesh.uniform_tail (M : Mesh t D C) (hW : Admissible t W) (hC : 1 ≤ C) (hE : 1 ≤ E)
    (ha : 1 ≤ A) (hp : 0 < p) (h : Concentration t A p W)
    (hu : 1 ≤ u) (ht : 0 < t) (he : u ≤ reachRate (1/2)*t)
    (hw : (clocks t).real {ω | ¬ConeAccurate t 1 (1/2) v ω} ≤ 18*exp (-u))
    (hc : (clocks t).real {ω | ¬Central t (E*(A*u^p)*beta t) ω} ≤ E*exp (-u)) :
    (clocks t).real {ω | ¬EveryPair t D ((2*C+1+4*E)*(A*u^p)) ω W} ≤
      18*exp (-u) + (M.I.card * (E*exp (-u)) +
        (Points M).card * ((Points M).card * (11*exp (-u)))) := by
  let U := fun i => {ω | ¬SmallOn (fun x y => Q0 t x y ω) (cell M.m i) (E*(A*u^p)*beta t)}
  let V := fun x y : ℤ => {ω | ¬(|(y:ℝ)-x| ≤ t/2 → Controlled t x y (A*u^p) ω W)}
  have h₁ := sum_bad M.I U (fun i => (small_cell M.size i _).trans hc)
  have h₂ := sum_bad (Points M) (fun x => ⋃ y ∈ Points M, V x y)
    (fun x => sum_bad (Points M) (V x) (failure_pair h hu ht he x))
  apply le_trans _ ((measureReal_union_le _ _).trans
    (add_le_add hw ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))))
  apply PressureBlocks.real_mono_ae
  filter_upwards [finite_depth t,clocks_consistent t] with ω hd hω hn
  by_contra hf
  obtain ⟨ha',hb'⟩ := not_or.mp hf
  obtain ⟨hc',hd'⟩ := not_or.mp hb'
  exact hn (M.interpolate hW hC hE (one_le_mul_of_one_le_of_one_le ha (one_le_rpow hu hp.le))
    ht hω hd (by_contra fun h => ha' h)
    (fun i hi => by_contra fun h => hc' (Set.mem_iUnion₂.mpr ⟨i,hi,h⟩))
    (fun x hx y hy => by_contra fun h => hd' (Set.mem_iUnion₂.mpr
      ⟨x,hx,Set.mem_iUnion₂.mpr ⟨y,hy,h⟩⟩)))

end
end KPZ.Centered
