module

public import KPZ.Response.Segment
public import KPZ.Response.Canonical

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Calibration

open scoped Exposure

namespace Force

variable {s t : ℝ≥0} {x y z : ℤ} {ω η : Slice} {A B C p q : ℝ}

def reach (x y : ℤ) (A : ℝ) :=
  {ω : Slice | ∃ u, Segment ω x u ∧ endpoint x u = y ∧ A ≤ score u}

theorem measurable_reach (x y : ℤ) (A : ℝ) : MeasurableSet (reach x y A) := by
  simp only [reach,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ => (Segment.measurable _ _).inter
    ((MeasurableSet.const _).inter (MeasurableSet.const _))

theorem of_score (hc : Consistent ω) (hd : FiniteDepth ω x)
    {k : ℕ} (hk : passageScore x y ω = ↑k) (ha : A ≤ k) : ω ∈ reach x y A := by
  obtain ⟨u,h,he,hs⟩ := Segment.attained hc hd hk
  exact ⟨u,h,he,by rwa [hs]⟩

theorem reach_mono (h : ω ∈ reach x y A) (ha : B ≤ A) : ω ∈ reach x y B := by
  obtain ⟨u,h,he,hs⟩ := h
  exact ⟨u,h,he,ha.trans hs⟩

theorem concatenate (h : ω ∈ reach x y A) (g : η ∈ reach y z B) (hc : C ≤ A+B) :
    join (ω,η) ∈ reach x z C := by
  obtain ⟨u,hu,rfl,hs⟩ := h
  obtain ⟨v,hv,he,ht⟩ := g
  refine ⟨u++v,?_,by rwa [endpoint_append],?_⟩
  · filter_upwards [hu,hv] with D hD hD'
    exact hD.append hD'
  rw [score_append,Nat.cast_add]
  exact hc.trans (add_le_add hs ht)

theorem product_bound {U V W : Set Slice} (hW : MeasurableSet W)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : p ≤ (clocks s).real U) (hv : q ≤ (clocks t).real V)
    (h : ∀ ω ∈ U, ∀ η ∈ V, join (ω,η) ∈ W) :
    p*q ≤ (clocks (s+t)).real W := by
  rw [← (join_clocks s t).measureReal_preimage hW.nullMeasurableSet]
  apply le_trans (mul_le_mul hu hv hq (hp.trans hu))
  rw [← measureReal_prod_prod]
  exact measureReal_mono (fun r hr => h _ hr.1 _ hr.2)

theorem compose (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : p ≤ (clocks s).real (reach x y A)) (hv : q ≤ (clocks t).real (reach y z B))
    (hc : C ≤ A+B) :
    p*q ≤ (clocks (s+t)).real (reach x z C) :=
  product_bound (measurable_reach _ _ _) hp hq hu hv fun _ h _ g => concatenate h g hc

theorem boxes_tendsto (e : ℤ ≃ ℤ) : Tendsto (boxes e) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop ((boxes e).symm B)] with D hD
  rw [← (boxes e).apply_symm_apply B]
  exact Finset.map_subset_map.mpr hD

theorem reflected (h : ω ∈ reach x y A) :
    relabel (Equiv.neg ℤ) ω ∈ reach (-x) (-y) A := by
  obtain ⟨u,hu,rfl,hs⟩ := h
  refine ⟨u.map Move.flip,?_,endpoint_flip _ _,by rwa [score_flip]⟩
  filter_upwards [(boxes_tendsto (Equiv.neg ℤ)).eventually hu] with D hd
  exact hd.flip

theorem translated (h : ω ∈ reach x y A) (a : ℤ) :
    relabel (Equiv.addRight (-a)) ω ∈ reach (x+a) (y+a) A := by
  obtain ⟨u,hu,rfl,hs⟩ := h
  refine ⟨u,?_,endpoint_shift _ _ _,hs⟩
  filter_upwards [(boxes_tendsto (Equiv.addRight (-a))).eventually hu] with D hd
  simpa [relabel] using hd.shift a

theorem reverse (t : ℝ≥0) (x y : ℤ) (A : ℝ) :
    (clocks t).real (reach x y A) ≤ (clocks t).real (reach y x A) := by
  let e := Equiv.addRight (-(x+y))
  have h := (relabel_clocks e t).comp (relabel_clocks (Equiv.neg ℤ) t)
  rw [← h.measureReal_preimage (measurable_reach y x A).nullMeasurableSet]
  refine measureReal_mono ?_
  intro ω hω
  have hv := translated (reflected hω) (x+y)
  rw [show -x+(x+y) = y by omega,show -y+(x+y) = x by omega] at hv
  exact hv

end Force

end Response

end
end KPZ
