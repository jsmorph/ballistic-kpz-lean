module

public import KPZ.Response.SpatialData

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {E C : Box} {i j : ℤ} {R S : ℕ}

theorem walk_mask (hE : edges i R ⊆ E) (hj : j ∈ window 0 R) (x : Heights) :
    walk j (translate i (mask E x)) = walk j (translate i x) := by
  rw [mem_window] at hj
  unfold walk translate mask
  congr 1
  all_goals
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_Ioc] at ha
    rw [ite_eq_left (hE (by rw [mem_edges]; omega))]

theorem restricted_mask (t : ℝ≥0) (floor : ℝ) (hE : edges i R ⊆ E) (x : Heights) (r : History) :
    restricted t R floor (translate i (mask E x)) r = restricted t R floor (translate i x) r := by
  unfold restricted
  congr 1
  apply Finset.sup'_congr _ rfl
  intro q hq
  have hj := (Finset.mem_product.mp hq).1
  simp only [value,walk_mask hE hj]

theorem localGain_determined (V t : ℝ≥0) (floor : ℝ)
    (hE : edges i R ⊆ E) (hC : window i R ⊆ C) :
    Determined (sampleLaw V t) (data E C) (localGain t R floor i) := by
  let φ (p : Heights × History) :=
    (translate i p.1,(restrict (window i R) p.2).map (Equiv.addRight i).symm)
  have hm : Measurable φ := by
    have h : Measurable
        (fun r : History => (restrict (window i R) r).map (Equiv.addRight i).symm) :=
      .of_discrete
    exact ((translate_law V i).measurable.comp measurable_fst).prodMk (h.comp measurable_snd)
  refine ⟨_,(measurable_restricted t R floor).comp hm,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (clocks_consistent t)] with p hp
  simp only [Function.comp_apply,φ,data,Prod.map,localGain,restricted_mask t floor hE,
    hp (window i R) C hC]

theorem edges_mono (h : R ≤ S) (i : ℤ) : edges i R ⊆ edges i S := by
  intro j hj
  rw [mem_edges] at hj ⊢
  omega

theorem endpointGap_walk (R : ℕ) (x : Heights) :
    endpointGap walk R x = ∑ j ∈ edges 0 R, x j := by
  simpa only [endpointGap,Pi.sub_apply,edges,zero_sub,zero_add] using walk_sub (by omega : -(R : ℤ) ≤ R) x

theorem endpointGap_sub (h : R ≤ S) (x : Heights) :
    (endpointGap walk S - endpointGap walk R) x = ∑ j ∈ edges 0 S \ edges 0 R, x j := by
  rw [Pi.sub_apply,endpointGap_walk,endpointGap_walk,sub_eq_iff_eq_add]
  exact (Finset.sum_sdiff (edges_mono h 0)).symm

private theorem sum_determined (V t : ℝ≥0) {J : Box} (hJ : J ⊆ E) (C : Box) :
    Determined (sampleLaw V t) (data E C)
      (fun p => ∑ j ∈ J, p.1 j) := by
  refine ⟨fun p => ∑ j ∈ J, p.1 j,by fun_prop,?_⟩
  refine Eventually.of_forall fun p => ?_
  simp only [Function.comp_apply,data,Prod.map]
  exact Finset.sum_congr rfl fun j hj => by rw [mask,ite_eq_left (hJ hj)]

theorem endpointGap_determined (V t : ℝ≥0) (hE : edges 0 R ⊆ E) (C : Box) :
    Determined (sampleLaw V t) (data E C) (endpointGap walk R ∘ Prod.fst) := by
  have h : endpointGap walk R = fun x => ∑ j ∈ edges 0 R, x j := funext (endpointGap_walk R)
  rw [h]
  exact sum_determined V t hE C

theorem outerGap_determined (V t : ℝ≥0) (h : R ≤ S) (hE : edges 0 S \ edges 0 R ⊆ E)
    (C : Box) : Determined (sampleLaw V t) (data E C)
      ((endpointGap walk S - endpointGap walk R) ∘ Prod.fst) := by
  rw [show endpointGap walk S - endpointGap walk R =
    fun x => ∑ j ∈ edges 0 S \ edges 0 R, x j from funext (endpointGap_sub h)]
  exact sum_determined V t hE C

end Response

end
end KPZ
