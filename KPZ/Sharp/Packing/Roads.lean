module

public import KPZ.Sharp.Packing.Lanes

@[expose] public section

namespace KPZ.Sharp.Packing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower ProbabilityTheory

variable {g : Grid} {c : Setup} {b : ℝ} {s : Bool} {ω η : Inputs} {p : Point}
  {v : Vertex} {i j : ℤ}

def seeded (g : Grid) (c : Setup) (s : Bool) : Rule c.f where
  site ω := c.r.site (sample g c 0 s ω)
  measurable t := (c.r.measurable t).comp (sample_law _ _ _ _).measurable
  steps ω := c.r.steps _
  tracks ω := c.r.tracks _
  periodic ω t := by
    have hh := sample_later g c 0 s ω 1
    simp only [later,slot_one] at hh
    rw [c.r.periodic,hh]
  locality ω η t h := c.r.locality _ _ t (fun z hz => complete_agree _ _ _ (h z hz))

def auxiliary (g : Grid) (c : Setup) (s : Bool) : Label c.f := ⟨seeded g c s,false⟩

theorem auxiliary_site (h : across c (origin p) = b) (g : Grid) (s : Bool) (ω : Inputs) :
    ((auxiliary g c s).route p).site ω = ((c.label false).route p).site (sample g c b s ω) := by
  funext t
  change c.r.site (sample g c 0 s (shift p ω)) _ + _ =
    c.r.site (shift p (sample g c b s ω)) _ + _
  rw [sample_shift,h,zero_add]

theorem seeded_bits (hg : FrameAt g c) (ω : Inputs) (s : Bool) (t : ℤ) :
    (sample g c 0 s ω).1 t ((seeded g c s).site ω t) = ω.1 t ((seeded g c s).site ω t) := by
  apply sample_bit
  have hv := hg.at_site false 0 (sample g c 0 s ω) t
  have he : ((c.label false).route 0).site (sample g c 0 s ω) t = (seeded g c s).site ω t := by
    change c.r.site (shift 0 (sample g c 0 s ω)) (t-0) + 0 = _
    rw [shift_zero,sub_zero,add_zero]
    rfl
  simp only [pointAt,he,normal,Bool.false_eq_true,ite_false,origin,Prod.fst_zero,
    Prod.snd_zero] at hv
  rw [show across c (.site 0 0) = 0 by simp [across,time_site,space_site]] at hv
  exact hv.trans (by linarith [g.s_pos])

theorem seeded_charge (hg : FrameAt g c) (s : Bool) (ω : Inputs) (j : ℤ) (n : ℕ) :
    (seeded g c s).chargeAt c.Λ j n ω = c.r.chargeAt c.Λ j n (sample g c 0 s ω) := by
  have he : c.r.site (sample g c 0 s ω) = (seeded g c s).site ω := rfl
  unfold Rule.chargeAt Road.travel
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [he,stepCost,cost,pay,seeded_bits hg]

theorem seeded_mean (hg : FrameAt g c) (s : Bool) :
    (seeded g c s).mean c.Λ = c.r.mean c.Λ := by
  unfold Rule.mean
  simp only [seeded_charge hg]
  exact integral_preserving (sample_law _ _ _ _) (c.r.charge_regular _ _ _).1

theorem auxiliary_mean (hg : FrameAt g c) (s : Bool) :
    (auxiliary g c s).road.mean c.Λ ≤ c.β :=
  (seeded_mean hg s).le.trans c.mean

theorem auxiliary_track (hg : FrameAt g c) (h : across c (origin p) = b)
    (hv : Through (((auxiliary g c s).route p).site ω) v) :
    |across c v-b| ≤ g.s/1000 := by
  rw [auxiliary_site h] at hv
  rw [← h]
  exact hg.tracks hv

end
end KPZ.Sharp.Packing
