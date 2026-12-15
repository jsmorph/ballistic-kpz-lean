module

public import KPZ.Offers.Cylinder

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open Diameter

def Tracked (J : Prizes) (a S N : ℝ≥0) (A E : ℝ) (d : ℕ) (x : ℤ)
    (ξ : Timeline) : Prop :=
  ∃ i ∈ J.indices, ∃ u w v : List Move, Segment (ξ (0,a)) (J.site i) u ∧
    endpoint (J.site i) u = x ∧ Segment (ξ (a,a+S)) x w ∧
    Segment (ξ (a+S,N)) (endpoint x w) v ∧
    J.free (ξ (0,N)) ≤ J.reward i + score u + score w + score v + A ∧
    inside (window x d) x w ∧ speed*S-E ≤ score w

def Away (J : Prizes) (a S N : ℝ≥0) (A E : ℝ) (d : ℕ) (z : ℤ)
    (ξ : Timeline) : Prop := ∃ y, 5*d < (y-z).natAbs ∧ Tracked J a S N A E d y ξ

def Busy (J : Prizes) (a S N : ℝ≥0) (E : ℝ) (d : ℕ) (z : ℤ) : Set Timeline :=
  {ξ | ¬ Away J a S N 0 E d z ξ}

def Rare (J : Prizes) (a S N : ℝ≥0) (τ A E : ℝ) (d : ℕ) (z : ℤ) : Set Timeline :=
  {ξ | τ ≤ J.free (ξ (0,N)) ∧ (∃ x, (x-z).natAbs ≤ d ∧ Tracked J a S N A E d x ξ) ∧
    (J.free (ξ (0,N)) ≤ τ + A ∨ Away J a S N A E d z ξ)}

variable {J : Prizes} {τ E X : ℝ} {d : ℕ} {ξ : Timeline}

theorem tracked_measurable (J : Prizes) (a S N : ℝ≥0) (A E : ℝ) (d : ℕ) (x : ℤ) :
    MeasurableSet {ξ | Tracked J a S N A E d x ξ} := by
  simp only [Tracked,Set.ofPred_exists,Set.ofPred_and]
  refine MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter ?_
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun w =>
    MeasurableSet.iUnion fun v => ?_
  refine ((Segment.measurable _ _).preimage (measurable_pi_apply _)).inter
    ((MeasurableSet.const _).inter (((Segment.measurable _ _).preimage
    (measurable_pi_apply _)).inter (((Segment.measurable _ _).preimage
    (measurable_pi_apply _)).inter ?_)))
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    ((MeasurableSet.const _).inter (MeasurableSet.const _))

theorem busy_measurable (J : Prizes) (a S N : ℝ≥0) (E : ℝ) (d : ℕ) (z : ℤ) :
    MeasurableSet (Busy J a S N E d z) := by
  apply MeasurableSet.compl (s := {ξ | Away J a S N 0 E d z ξ})
  simp only [Away,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun _ =>
    (MeasurableSet.const _).inter (tracked_measurable _ _ _ _ _ _ _ _)

theorem maximum_bound (J : Prizes) (τ : ℝ) (hN : a+S ≤ N) :
    ∀ᵐ ξ ∂process, ∀ B : Box, let r := three B a (a+S) N ξ
      (middle J τ r).maximum r.2.1 ≤ max 0 (J.free (ξ (0,N)) - τ) := by
  have h₁ := a.coe_nonneg
  have h₂ := NNReal.coe_le_coe.mpr (le_add_of_nonneg_right S.coe_nonneg : a ≤ a+S)
  have h₃ := NNReal.coe_le_coe.mpr hN
  filter_upwards [concat h₁ h₂, concat (h₁.trans h₂) h₃, cut_depth 0 N]
    with ξ hj hk hd B
  dsimp only [middle,three]
  rw [Prices.maximum_sub]
  have h : (shifted J τ).maximum (ξ (0,N) B) ≤ max 0 (J.free (ξ (0,N)) - τ) := by
    apply Prices.upper (le_max_left _ _)
    rintro _ w _ ⟨i,hi,rfl,rfl⟩ hw
    have hh : (score w:ℝ) ≤ flatLevel (J.site i) (ξ (0,N)) :=
      Nat.cast_le.mpr (hw.le_best.trans ((hd _).le_seed B))
    exact le_max_of_le_right (by linarith only [hh,Prizes.le_free (J := J) hi (ξ (0,N))])
  rw [hk,hj] at h ⊢
  exact h

theorem Tracked.offer (h : Tracked J a S N A E d x ξ) (τ : ℝ) :
    ∀ᶠ B : Box in atTop, let r := three B a (a+S) N ξ
      ∃ w p, Path r.2.1 x w ∧ (middle J τ r).pay x (endpoint x w) p ∧
        J.free (ξ (0,N)) - τ ≤ p + score w + A ∧
        inside (window x d) x w ∧ speed*S-E ≤ score w := by
  obtain ⟨i,hi,u,w,v,hu,hx,hw,hv,hf,hb,hs⟩ := h
  filter_upwards [hu,hw,hv] with B hp hq hr
  exact ⟨w,J.reward i-τ+score u+score v,hq,⟨_,u,v,_,⟨i,hi,rfl,rfl⟩,hp,hx,hr,rfl⟩,
    by linarith only [hf], hb,hs⟩

theorem Away.deleted (h : Away J a S N A E d z ξ) (τ : ℝ) :
    ∀ᶠ B : Box in atTop, let r := three B a (a+S) N ξ
      J.free (ξ (0,N)) - τ ≤
        (middle J τ r).maximum (KPZ.restrict (B \ window z (2*(2*d))) r.2.1) + A := by
  obtain ⟨x,hx,ht⟩ := h
  obtain ⟨i,hi,u,w,v,hu,h',hw,hv,hf,hb,_⟩ := ht
  have ho : ∀ y, visits x w y → y ∉ window z (2*(2*d)) := by
    intro y hy hy'
    have hyx := hy.mem hb
    rw [mem_window] at hyx hy'
    omega
  filter_upwards [hu,hw,hv,eventually_outside ho] with B hp hq hr he
  exact le_trans (show J.free (ξ (0,N)) - τ ≤
    J.reward i-τ+score u+score v+score w+A by linarith only [hf])
    (add_le_add_left (Prices.offer (P := middle J τ (three B a (a+S) N ξ))
      ⟨_,u,v,_,⟨i,hi,rfl,rfl⟩,hp,h',hr,rfl⟩ (he.restrict hq)) _)

theorem rare (J : Prizes) (τ : ℝ) (h : Panels t n (2*d) m C p X)
    (ha : 0 < a) (hN : a+S ≤ N) (hS : S = n*t) (hA : A ≤ beta t/2) (z : ℤ) :
    process.real (Rare J a S N τ A (n*beta t) d z) ≤
      loss t n (2*d) m C p X + 4/(p*X) * process.real (Busy J a S N (n*beta t) d z) := by
  have hp := h.prob
  have hX := h.scale
  have he : ∀ᶠ B : Box in atTop, window z (2*(2*d)) ⊆ B := eventually_ge_atTop _
  refine bound_limit (show 0 ≤ 4/(p*X) by positivity)
    (he.mono fun B hB => cylinder J τ h ha hN hS hB) ?_ ?_ (busy_measurable _ _ _ _ _ _ _)
    (fun B => (Set.to_countable _).measurableSet.preimage (three_histories ha
      (lt_add_of_pos_right _ (by rw [hS]; have := h.time; have := h.count; positivity)) hN B).measurable)
  · filter_upwards [maximum_bound J τ hN] with ξ hξ hu
    obtain ⟨hτ,⟨x,hx,ht⟩,hf⟩ := hu
    have hd : ∀ᶠ B : Box in atTop, let r := three B a (a+S) N ξ
        J.free (ξ (0,N)) - τ ≤
          (middle J τ r).maximum (KPZ.restrict (B \ window z (2*(2*d))) r.2.1) + A := by
      rcases hf with hh|hh
      · exact Eventually.of_forall fun B => (show J.free (ξ (0,N)) - τ ≤ A by linarith).trans
          (le_add_of_nonneg_left (Prices.nonneg _ _))
      exact hh.deleted τ
    filter_upwards [ht.offer τ,hd] with B hB hd
    obtain ⟨w,q,hw,hq,hg,hi,hs⟩ := hB
    have hh := hξ B
    rw [max_eq_right (sub_nonneg.mpr hτ)] at hh
    refine ⟨hh.trans (hd.trans (add_le_add_right hA _)),x,w,hw,⟨q,hq,hh.trans
      (hg.trans (add_le_add_right hA _))⟩,?_,?_⟩
    · apply inside.of_visits
      intro y hy
      have h' := hy.mem hi
      rw [mem_window] at h' ⊢
      omega
    · rw [hS,NNReal.coe_mul,NNReal.coe_natCast] at hs
      linarith only [hs]
  · filter_upwards [maximum_bound J τ hN] with ξ hξ hv
    have hd : Away J a S N 0 (n*beta t) d z ξ := not_not.mp hv
    filter_upwards [hd.deleted τ] with B hB
    have hb := hξ B
    simp only [add_zero] at hB
    exact not_lt.mpr (hb.trans (max_le (Prices.nonneg _ _) hB))

end
end KPZ.Offers
