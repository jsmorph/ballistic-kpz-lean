module

public import KPZ.Targets

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

theorem Path.last_ring {r : History} {i : ℤ} {w : List Move} (p : Path r i w) (hw : w ≠ []) :
    ∃ j ∈ window (endpoint i w) 1, j ∈ r := by
  induction p with
  | nil => contradiction
  | skip hn _ ih =>
    obtain ⟨j,hj,h⟩ := ih hw
    exact ⟨j,hj,List.mem_cons_of_mem _ h⟩
  | @act x r w a p ih =>
    by_cases he : w = []
    · subst w
      refine ⟨x,?_,List.mem_cons_self⟩
      rw [endpoint,endpoint,mem_window]
      cases a <;> simp [Move.dest]
    obtain ⟨j,hj,h⟩ := ih he
    exact ⟨j,hj,List.mem_cons_of_mem _ h⟩

def rings (i : ℤ) := {ω : Slice | 1 ≤ (best (ω {i}) i : ℝ)}

theorem measurable_rings (i : ℤ) : MeasurableSet (rings i) :=
  (show MeasurableSet {r : History | 1 ≤ (best r i : ℝ)} from
    .of_discrete).preimage (clocks_in 0 {i}).measurable

theorem rings_of_mem {ω : Slice} (hc : Consistent ω) {B : Box} {i : ℤ} (hi : i ∈ ω B) :
    ω ∈ rings i := by
  have hu := (hc.sublist (show B ⊆ insert i B from Finset.subset_insert _ _)).mem hi
  have h : i ∈ ω {i} := by
    rw [← hc {i} (insert i B) (by simp)]
    exact List.mem_filter.mpr ⟨hu,by simp⟩
  have h₁ : 1 ≤ best (ω {i}) i := by
    apply le_trans _ (best_mono (List.singleton_sublist.mpr h) i)
    exact (best_replicate i 1).ge
  change (1 : ℝ) ≤ (best (ω {i}) i : ℝ)
  exact_mod_cast h₁

theorem ring_prob (t : ℝ≥0) (i : ℤ) : (clocks t).real (rings i) ≤ t := by
  have hi := (single_clock i t).integrable_comp_of_integrable (poisson_first_moment t).1
  have h := mul_meas_ge_le_integral_of_nonneg (f := fun ω : Slice => (best (ω {i}) i : ℝ))
    (Eventually.of_forall fun _ => by exact Nat.cast_nonneg _) hi 1
  rw [one_mul,integral_preserving (single_clock i t) (f := (Nat.cast : ℕ → ℝ)) .of_discrete,
    (poisson_first_moment t).2] at h
  exact h

def arrival (x : ℤ) (k : ℕ) (t : ℝ≥0) := (clocks t).real {ω | (point x k).arrived ω}

theorem arrival_step (x : ℤ) (k : ℕ) (s t : ℝ≥0) :
    arrival x k s ≤ arrival x k (s+t) ∧ arrival x k (s+t) ≤ arrival x k s + 3*t := by
  let P := point x k
  let S := {ω | P.arrived ω}
  let D := ⋃ i ∈ window x 1, rings i
  let m := (clocks s).prod (clocks t)
  have hd : MeasurableSet D := MeasurableSet.biUnion (window x 1).countable_toSet
    fun i _ => measurable_rings i
  have hu : (clocks t).real D ≤ 3*t := by
    apply le_trans (measureReal_biUnion_finset_le (window x 1) rings)
    apply le_trans (Finset.sum_le_sum fun i _ => ring_prob t i)
    have hc : (window x 1).card = 3 := by rw [window,Int.card_Icc]; omega
    simp [hc]
  have hj : m.real (join ⁻¹' S) = arrival x k (s+t) :=
    (join_clocks s t).measureReal_preimage P.measurable_arrived.nullMeasurableSet
  have h₁ : m.real (Prod.fst ⁻¹' S) = arrival x k s :=
    measurePreserving_fst.measureReal_preimage P.measurable_arrived.nullMeasurableSet
  have h₂ : m.real (Prod.snd ⁻¹' D) = (clocks t).real D :=
    measurePreserving_snd.measureReal_preimage hd.nullMeasurableSet
  rw [← hj,← h₁]
  constructor
  · refine measureReal_mono ?_ (measure_ne_top m _)
    rintro ⟨ω,η⟩ ⟨B,h⟩
    exact ⟨B,P.mono (List.sublist_append_left _ _) h⟩
  · apply le_trans _ ((measureReal_union_le (μ := m) (Prod.fst ⁻¹' S) (Prod.snd ⁻¹' D)).trans
      (add_le_add le_rfl (h₂.le.trans hu)))
    apply ENNReal.toReal_mono (measure_ne_top m _)
    apply measure_mono_ae
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (clocks_consistent t)] with p hc
    rintro ⟨B,w,q,hx,hs⟩
    change Path (p.1 B ++ p.2 B) 0 w at q
    obtain ⟨u,v,rfl,pu,pv⟩ := q.split
    by_cases hv : v = []
    · subst v
      rw [List.append_nil] at hx hs
      exact Or.inl ⟨B,u,pu,hx,hs⟩
    · rw [endpoint_append] at hx
      obtain ⟨i,hi,h⟩ := pv.last_ring hv
      rw [hx] at hi
      exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,rings_of_mem hc h⟩⟩)

theorem arrival_mono (x : ℤ) (k : ℕ) : Monotone (arrival x k) := by
  intro s t h
  simpa only [add_tsub_cancel_of_le h] using (arrival_step x k s (t-s)).1

theorem arrival_lipschitz (x : ℤ) (k : ℕ) : LipschitzWith 3 (arrival x k) := by
  have h (s t : ℝ≥0) (hst : s ≤ t) :
      dist (arrival x k s) (arrival x k t) ≤ 3 * dist s t := by
    have he := (arrival_step x k s (t-s)).2
    rw [add_tsub_cancel_of_le hst,NNReal.coe_sub hst] at he
    rw [Real.dist_eq,NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (arrival_mono x k hst)),
      abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hst))]
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro s t
  norm_num
  rcases le_total s t with hh|hh
  · exact h _ _ hh
  · rw [dist_comm,dist_comm s t]
    exact h _ _ hh

theorem arrival_compl (x : ℤ) (k : ℕ) (t : ℝ≥0) :
    (clocks t).real {ω | ¬(point x k).arrived ω} = 1 - arrival x k t :=
  probReal_compl_eq_one_sub (point x k).measurable_arrived

theorem arrival_limit (x : ℤ) (k : ℕ) : Tendsto (arrival x k) atTop (𝓝 1) := by
  have h := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hc : exp (-1) - 1 < 0 := sub_neg.mpr (exp_lt_one_iff.mpr (by norm_num))
  have he := (tendsto_exp_atBot.comp
    (h.atTop_mul_const_of_neg hc)).div_const (exp (-1 * (point x k).meanTime))
  rw [zero_div] at he
  have ht : Tendsto (fun t => 1 - arrival x k t) atTop (𝓝 0) := by
    refine squeeze_zero (fun t => by rw [← arrival_compl]; exact measureReal_nonneg) (fun t => ?_) he
    have hh := (point_reachable x k).late t (show (-1 : ℝ) ≤ 0 by norm_num)
    rw [← arrival_compl,Measure.real]
    simp only [Function.comp_apply,id_eq,mul_comm (t : ℝ),← exp_sub]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans (ENNReal.toReal_ofReal (exp_pos _).le).le
  simpa using ht.const_sub 1

end
end KPZ
