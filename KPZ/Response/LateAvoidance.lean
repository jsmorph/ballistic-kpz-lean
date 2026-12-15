module

public import KPZ.Response.LatePositions

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

variable {n : ℕ} {a b N t : ℝ≥0} {A D E z d q c : ℝ}
    {r : Sequence (n+2)} {W U : Itinerary (n+2)}

def Hits (R : Sequence (n+2)) (W U : Itinerary (n+2)) :=
  Meets (endpoint 0 (W 0)) (joined (center W)) (endpoint 0 (U 0))
    (joined (center U)) (joined (center R))

def missed (t : ℝ≥0) (n : ℕ) (D z A E : ℝ) : Set (Sequence (n+2)) :=
  {r | ∃ W, r ∈ choice 0 0 W ∧
    Avoids 0 W (core n) (sites D 0 W) z (speed*t) (z*(2*E+A)) r}

theorem missed_bound (B : Box) (hv : StrictMono (times a N t n)) (hf : Fresh d q c t)
    (hd : 0 < d) (hq : 0 < q) (ht : 0 < t) (A E : ℝ) :
    process.real {ξ | pieces (times a N t n) B ξ ∈
      missed t n (d*spatialWidth t) (q/beta t) A E} ≤
        exp (q/beta t*(2*E+A) - n*c) := by
  let P := missed t n (d*spatialWidth t) (q/beta t) A E
  change process.real (pieces (times a N t n) B ⁻¹' P) ≤ _
  rw [(pieces_law hv B).measureReal_preimage (Set.to_countable P).measurableSet.nullMeasurableSet]
  have he := hf.avoidance hq B (spans (times a N t n)) 0 0 (core n) (duration a N t)
    (sites (d*spatialWidth t) 0) (fun w i _ => narrow_sites (mul_pos hd (spatialWidth_pos ht)).le
      0 w i) (q/beta t*(2*E+A))
  rw [core_card] at he
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (exp_pos _).le)

theorem hits (hz : 0 < z) (hW : r ∈ choice 0 0 W) (hU : Follows 0 U r)
    (hs : speed*(n*t:ℝ) - (2*E+A) ≤ score (joined (center U)))
    (hc : ∀ i ∈ core n, |(site 0 W i:ℝ)-site 0 U i| ≤ D/2)
    (h : r ∉ missed t n D z A E) : Hits r W U := by
  by_contra hn
  refine h ⟨W,hW,site 0 U,U,fun i hi => ⟨near_sites (hc i hi),hU i,?_⟩,?_⟩
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
    change ¬ Meets (site 0 W k.castSucc.succ) _ (site 0 U k.castSucc.succ) _ _
    rw [site_center,site_center]
    exact fun hm => hn (meet_joined (center_follows hW.1) (center_follows hU) k hm)
  rw [core_sum]
  linarith only [mul_le_mul_of_nonneg_left hs hz.le]

/-- Every near path from zero meets the selected optimizer in [a,b]. -/
def Touches (a b N : ℝ≥0) (A : ℝ) (ξ : Timeline) (B : Box) :=
  ∀ ⦃p u v w f g⦄, Selected 0 0 (p++u++v) (ξ (0,N) B) →
    Path (ξ (0,a) B) 0 p → Path (ξ (a,b) B) (endpoint 0 p) u →
    Path (ξ (0,N) B) 0 (w++f++g) → Path (ξ (0,a) B) 0 w →
    Path (ξ (a,b) B) (endpoint 0 w) f → High N A ξ (w++f++g) →
    Meets (endpoint 0 p) u (endpoint 0 w) f (ξ (a,b) B)

theorem touches_measurable (a b N : ℝ≥0) (A : ℝ) (B : Box) :
    MeasurableSet {ξ | Touches a b N A ξ B} := by
  have hs (u v : ℝ) (F : Set History) :
      MeasurableSet {ξ : Timeline | ξ (u,v) B ∈ F} :=
    (Set.to_countable F).measurableSet.preimage
      ((measurable_pi_apply B).comp (measurable_pi_apply _))
  simp only [Touches,Set.ofPred_forall,imp_iff_or_not,Set.ofPred_or]
  refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun u =>
    MeasurableSet.iInter fun v => MeasurableSet.iInter fun w =>
    MeasurableSet.iInter fun f => MeasurableSet.iInter fun g => ?_
  have hh : MeasurableSet {ξ | High N A ξ (w++f++g)} :=
    measurableSet_le (by fun_prop) measurable_const
  refine (((((((hs a b {r | Meets (endpoint 0 p) u (endpoint 0 w) f r}).union hh.compl).union
    (hs a b {r | ¬ Path r (endpoint 0 w) f})).union (hs 0 a {r | ¬ Path r 0 w})).union
    (hs 0 N {r | ¬ Path r 0 (w++f++g)})).union (hs a b {r | ¬ Path r (endpoint 0 p) u})).union
    (hs 0 a {r | ¬ Path r 0 p})).union (hs 0 N {r | ¬ Selected 0 0 (p++u++v) r})

end Late

end Response

end
end KPZ
