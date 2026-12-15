module

public import KPZ.Sharp.Output.Best

@[expose] public section

namespace KPZ.Sharp.Output

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

namespace Route

variable {g : Grid} {c : Setup} {b : ℝ} (r : Route g c b) {ω η : Inputs}
  {i j : ℤ} {v : Vertex} {p : List Vertex} {q : ℝ}

theorem reachable (ω : Inputs) :
    ∃ p, Permitted (corridor g c b) (r.m ω).point (r.stop ω).point p := by
  let K (η : Inputs) := (r.single η).choose
  obtain ⟨_,p,hp,hs,_⟩ := Spend.chain (K := K) (m := r.m) (r.groups.size ω)
    (fun i _ => (r.single (later c i ω)).choose_spec) (r.single ω).choose_spec.starts
  exact ⟨p,hp.choose_spec.1.itinerary,hs⟩

theorem permitted_near (h : Permitted (corridor g c b) (r.m ω).point (r.stop ω).point p)
    (hv : v ∈ (r.m ω).point::p) : cell v ∈ box c.f 0 100000 := by
  obtain ⟨_,_,_,_,_,_,h₁,h₂⟩ := (h.1.realize c.Λ ω.1).split hv
  have hl := time_mono c h₁.time
  have hu := time_mono c h₂.time
  have hm := abs_le.mp (r.near ω)
  have hn := abs_le.mp (r.mark_time ω (r.groups.size ω))
  change _ ≤ time c (r.mark ω (r.groups.size ω)).point at hu
  have hs : |(time c v - space c v)/2-b| ≤ 20*g.s := h.2 _ hv
  rw [abs_le] at hs
  have ht : ((r.groups.size ω:ℤ):ℝ) ≤ 20000 := by exact_mod_cast r.groups.bound ω
  have hk : Lattice.distance 0 (c.tile v) ≤ 25000 := by
    rw [distance_bounds,Setup.tile]
    simp only [Prod.fst_zero,Prod.snd_zero,sub_zero,Nat.cast_ofNat]
    have hb := abs_le.mp r.center
    have hr := time_bounds c v
    have hw := space_bounds c v
    constructor <;> rw [← Int.cast_le (R := ℝ),Int.cast_abs,abs_le] <;> push_cast <;>
      constructor <;> linarith only [hb,hr,hw,hl,hu,hm,hn,hs,ht,g.s_le]
  have he := box_add (c.base_near.mpr hk) (c.cell_tile v)
  rw [c.base_zero] at he
  exact box_mono c.drift.le (by decide) he

theorem permitted_pay (h : Permitted (corridor g c b) (r.m ω).point (r.stop ω).point p) :
    walkPay c.Λ ω.1 (r.m ω).point p =
      walkPay c.Λ (extendBits _ (bits c ω)) (r.m ω).point p := by
  apply walkPay_eq (η := (extendBits _ (bits c ω),ω.2)) c.Λ
  intro v hv
  refine ⟨?_,rfl⟩
  have he := r.permitted_near h hv
  simp [extendBits,he,bits,view]

theorem path_optimal (ω : Inputs) :
    Optimal c.Λ (corridor g c b) (r.m ω).point (r.stop ω).point ω.1 (r.path ω) := by
  have h := best_optimal c.Λ _ _ _ (extendBits _ (bits c ω)) (r.reachable ω)
  refine ⟨h.1,fun p hp => ?_⟩
  rw [path,r.permitted_pay hp,r.permitted_pay h.1]
  exact h.2 p hp

def reward (ω : Inputs) := walkPay c.Λ ω.1 (r.m ω).point (r.path ω)

theorem path_walk (ω : Inputs) :
    Walk c.Λ ω.1 (r.m ω).point (r.stop ω).point (r.reward ω) (r.path ω) :=
  (r.path_optimal ω).1.1.realize _ _

theorem cost_le (h : Spend g c b ω (r.m ω) (r.stop ω) q) :
    c.cost (r.m ω) (r.stop ω) (r.reward ω) ≤ q := by
  obtain ⟨x,p,hp,hs,ht⟩ := h
  apply le_trans _ ht
  rw [← hp.pay]
  have hr : walkPay c.Λ ω.1 (r.m ω).point p ≤ r.reward ω :=
    (r.path_optimal ω).2 p ⟨hp.choose_spec.1.itinerary,hs⟩
  exact add_le_add_left (sub_le_sub
    (div_le_div_of_nonneg_right (sub_le_sub le_rfl hr) c.positive.le) le_rfl) _

end Route

end
end KPZ.Sharp.Output
