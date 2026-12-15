module

public import KPZ.NestGrid.Packing
public import KPZ.Fields.Scales
public import KPZ.Calibration.RegularWidth

@[expose] public section

namespace KPZ.Response.Coordinates.Nest

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration

variable {Q C : ℝ} {r : ℝ≥0} {M : ℝ≥0∞}

private theorem of_estimate (hQ : 100 ≤ Q) (hr : 16 ≤ (r:ℝ)) (hw : 2 ≤ spatialWidth r)
    (h : Coarse.Estimate (frame Q r) (Lattice.degree Q) 2 (1/10) (C*beta (6*r)) M)
    (N : ℝ≥0) (e : Experiment) : Nonempty (ProbeGrid Q C r N e M) := by
  obtain ⟨S₀,hS₀,h⟩ := h
  let S := insert 0 (insert (N:ℝ) (S₀ ∪ ⋃ z, Annulus.times (frame Q r z)))
  have hs : S.Countable :=
    ((hS₀.union (Set.countable_iUnion fun _ => Annulus.times_countable _)).insert _).insert _
  obtain ⟨T,hT,hB⟩ := h S (fun _ hi => .inr (.inr (.inl hi))) hs
  have h₀ : 0 ∈ Band.cuts S := Band.subset_cuts _ (.inl rfl)
  have hN : (N:ℝ) ∈ Band.cuts S := Band.subset_cuts _ (.inr (.inl rfl))
  have hr' : 0 < r := NNReal.coe_pos.mp (by linarith)
  have ready : ∀ z ∈ Lattice.centers r N, (frame Q r z).Ready (Band.cuts S) N := by
    intro z hz
    obtain ⟨hl,hu,_⟩ := Lattice.mem hz
    exact frame_ready hQ hr' (by linarith) h₀ hN
      (fun _ ht => Band.subset_cuts _ (.inr (.inr (.inr (Set.mem_iUnion.mpr ⟨z,ht⟩))))) hl hu
  have valid (J : Prizes) : ∀ᵐ y ∂law, (Annulus.objective J N).Valid y := by
    filter_upwards [Annulus.sampled hs] with y hy using hy.valid h₀ hN N.coe_nonneg J
  refine ⟨Band.cuts S, Band.cuts_countable hs, Lattice.centers r N, T, Lattice.pick r,
    Lattice.chosen hr hw, ready, fun z _ => frame_tiles hQ hr' z, fun z _ => hT z,
    fun z _ => Coarse.screened_measurable hs hT _ _ _ z, ?_⟩
  intro s hsub U hU hout
  apply hB s (Lattice.packed hQ hr hw hsub)
  exact ⟨fun z hz => ready _ (hsub hz), valid e.A, valid e.B, hU, fun z hz =>
    (hout z hz).mono (Set.compl_subset_compl.mpr (frame_tiles hQ hr' z))⟩

theorem probe_grid (hQ : 100 ≤ Q) (hC : 1 ≤ C) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ l : ℕ in atTop, ∀ (N : ℝ≥0) (e : Experiment),
      Nonempty (ProbeGrid Q C (2^l) N e M) := by
  obtain ⟨M,hM,h⟩ := Coarse.coarse_moment (Lattice.degree Q) 2 hC
    (by norm_num : 0 < (1:ℝ)/10) (by norm_num)
  have hr := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ≥0) < 2)
  have ht := hr.const_mul_atTop (by norm_num : (0:ℝ≥0) < 6)
  have hw := (spatialWidth_tendsto Fields.beta_growth).comp hr
  refine ⟨M,hM,?_⟩
  filter_upwards [hr.eventually_ge_atTop 16, hw.eventually_ge_atTop 2, ht.eventually h]
    with l hl hw h
  exact of_estimate hQ (by exact_mod_cast hl) hw (h _ (frame_uniform Q (2^l)))

end
end KPZ.Response.Coordinates.Nest
