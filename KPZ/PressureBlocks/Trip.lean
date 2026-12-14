module

public import KPZ.PressureBlocks.Forced
public import KPZ.Barrier.Mean

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Barrier Fields Real

variable {n i j : ℕ} {S U : Set ℤ} {x y : ℤ} {r s : ℝ} {D : Box} {ω : Sample n}
  {P : Track}

theorem trip_of_offer (hc : Coherent ω) (h : slab 0 n ω ∈ offer n x y r) :
    ∃ D P, Trip D (fun i => ω i D) P ∧ P.site 0 = x ∧ P.site n = y ∧ charge P 0 n < r := by
  obtain ⟨A,k,hl,hk⟩ := h
  let B := insert y A
  let Z : Zone := ⟨B, ∑ i : Fin n, ∑ z ∈ B, (depth (ω i B) z:ℝ),by positivity⟩
  have hd : Local Z ω := by
    intro i z hz
    change (depth (ω i B) z:ℝ) ≤ ∑ j : Fin n, ∑ z ∈ B, (depth (ω j B) z:ℝ)
    apply le_trans _ (Finset.single_le_sum (f := fun j => ∑ z ∈ B, (depth (ω j B) z:ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun z => (depth (ω i B) z:ℝ)) (fun _ _ => by positivity) hz
  have hl' : Leg (slab 0 n ω Z.domain) x y k :=
    hl.mono ((slab_consistent hc (Nat.zero_le n) le_rfl).sublist (Finset.subset_insert _ _))
  obtain ⟨P,hp,hx,hy,he⟩ := connect_of_leg hc hd (Nat.zero_le n) le_rfl
    (show y ∈ Z.domain from Finset.mem_insert_self _ _) hl'
  refine ⟨B,P,hp.trip hc,hx,hy,he.trans_lt ?_⟩
  simpa [span] using hk

theorem link_of_trip (hp : Trip D (fun i => ω i D) P) (hij : i ≤ j) (hj : j ≤ n)
    (hiS : P.site i ∈ S) (hjU : P.site j ∈ U) (hc : charge P i j < r) :
    ω ∈ link (block 0 n S) (block 0 n U) r := by
  obtain ⟨k,hk,he⟩ := hp.leg hij hj
  refine ⟨(i,P.site i),⟨⟨Nat.zero_le _,by simpa using hij.trans hj⟩,hiS⟩,
    (j,P.site j),⟨⟨Nat.zero_le _,by simpa⟩,hjU⟩,hij,D,k,hk,?_⟩
  change speed*((((j-i:ℕ):ℝ≥0)):ℝ)-k < r
  rw [← span_eq hij,← he]
  exact hc

theorem passage_of_offer (hc : Coherent ω) (h : slab 0 n ω ∈ offers n S U r)
    (hS : ω ∉ link (block 0 n S) (block 0 n Set.univ) (-s))
    (hU : ω ∉ link (block 0 n Set.univ) (block 0 n U) (-s)) :
    Passage ω S U (r+2*s) := by
  obtain ⟨x,hx,y,hy,ho⟩ := h
  obtain ⟨D,P,hp,rfl,rfl,he⟩ := trip_of_offer hc ho
  refine ⟨D,P,hp,hx,hy,?_⟩
  intro i j _ hij hj
  have ha : -s ≤ charge P 0 i := le_of_not_gt
    (fun hl => hS (link_of_trip hp (Nat.zero_le i) (hij.trans hj) hx (Set.mem_univ _) hl))
  have hb : -s ≤ charge P j n := le_of_not_gt
    (fun hl => hU (link_of_trip hp hj le_rfl (Set.mem_univ _) hy hl))
  unfold charge at *
  linarith

theorem offers_law (n : ℕ) (S U : Set ℤ) (r : ℝ) :
    (clocks n).real (offers n S U r) = (grid 1 n).real
      {ω | slab 0 n ω ∈ offers n S U r} := by
  have hm : MeasurePreserving (slab 0 n) (grid 1 n) (clocks n) := by
    simpa using (slab_law (Nat.zero_le n) le_rfl)
  exact (hm.measureReal_preimage (offers_measurable _ _ _ _).nullMeasurableSet).symm

theorem passage_chance (n : ℕ) (S U : Set ℤ) (r s : ℝ) :
    (clocks n).real (offers n S U r) ≤
      (grid 1 n).real {ω | Passage ω S U (r+2*s)} +
      ((grid 1 n).real (link (block 0 n S) (block 0 n Set.univ) (-s)) +
       (grid 1 n).real (link (block 0 n Set.univ) (block 0 n U) (-s))) := by
  rw [offers_law]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  apply real_mono_ae
  filter_upwards [coherent_ae 1 n] with ω hc h
  by_cases hS : ω ∈ link (block 0 n S) (block 0 n Set.univ) (-s)
  · exact Or.inr (Or.inl hS)
  by_cases hU : ω ∈ link (block 0 n Set.univ) (block 0 n U) (-s)
  · exact Or.inr (Or.inr hU)
  exact Or.inl (passage_of_offer hc h hS hU)

theorem offer_of_cost_lt (h : cost S U ω < r) (hr : r ≤ speed*n) :
    slab 0 n ω ∈ offers n S U r := by
  obtain ⟨s,hs,hs'⟩ := exists_between h
  obtain ⟨D,P,hp,hx,hy,hl⟩ := passage_of_cost_lt hs (hs'.le.trans hr)
  obtain ⟨k,hk,he⟩ := hp.leg (Nat.zero_le n) le_rfl
  refine ⟨P.site 0,hx,P.site n,hy,D,k,hk,?_⟩
  rw [span,Nat.cast_zero,sub_zero] at he
  rw [NNReal.coe_natCast,← he]
  exact (hl 0 n le_rfl (Nat.zero_le _) le_rfl).trans_lt hs'


theorem offers_of_bound {M : ℝ} (h : Response.NormBound (grid 1 n) (cost S U) 1 M)
    (hr : 0 < r) (hm : 2*M ≤ r) (hr' : r ≤ speed*n) :
    1/2 ≤ (clocks n).real (offers n S U r) := by
  have hh := (mul_meas_ge_le_integral_of_nonneg
    (f := fun ω => |cost S U ω|) (Eventually.of_forall (fun _ => abs_nonneg _))
    (h.finite.integrable le_rfl).abs r).trans (h.mean_abs le_rfl)
  let E := {ω : Sample n | r ≤ |cost S U ω|}
  have he : MeasurableSet E := by
    apply measurableSet_le measurable_const
    simpa only [Real.norm_eq_abs] using (cost_measurable (n := n) S U).norm
  have hp : (grid 1 n).real E ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hr
    exact hh.trans (by linarith)
  rw [offers_law]
  apply le_trans (b := (grid 1 n).real Eᶜ)
  · rw [probReal_compl_eq_one_sub he]
    linarith
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hw
  have hc : |cost S U ω| < r := lt_of_not_ge hw
  exact offer_of_cost_lt ((le_abs_self _).trans_lt hc) hr'

end
end KPZ.PressureBlocks
