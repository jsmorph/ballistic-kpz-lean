module

public import KPZ.Recovery.Rule

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Penalty Road Local Junction Tests Realize
open scoped Classical
noncomputable section

open Sharp.Output

namespace Link

variable {c : Setup} (l : Link c)

def cut := -((nodeRadius l.P:ℤ)*c.f.layers)

theorem cut_le (ω : Inputs) : l.cut ≤ Road.after (c.node l.P 0 ω) := by
  have hd := l.path_source (ω := ω) List.mem_cons_self
  have hl : l.cut ≤ (cell (c.node l.P 0 ω)).1 := hd.1.1
  exact hl.trans ((show ∀ v : Vertex, (cell v).1 ≤ Road.after v from by
    intro v; cases v <;> simp [cell,Road.after]) _)

namespace Fits

variable {l : Link c} {f : Frame} (h : l.Fits f)

include h

def area (ω : Inputs) :=
  h.rule.chargeAt c.Λ l.cut (Road.after (c.node l.P 0 ω)-l.cut).toNat ω

def boundary (ω : Inputs) :=
  (h.area ω-overhead c.Λ (c.node l.P 0 ω))/c.β-c.nodeValue l.P 0 ω

theorem boundary_regular : Regular c.Λ h.boundary := by
  have hm := c.node_measurable l.P 0
  have hf := c.node_finite l.P 0
  have hh : Regular c.Λ (fun ω => h.area ω-overhead c.Λ (c.node l.P 0 ω)) := by
    let g (v : Vertex) := fun ω => h.rule.chargeAt c.Λ l.cut (Road.after v-l.cut).toNat ω -
      overhead c.Λ v
    have hg (v : Vertex) : Regular c.Λ (g v) := by
      have hi := h.rule.charge_regular c.Λ l.cut (Road.after v-l.cut).toNat
      exact ⟨hi.1.sub measurable_const,hi.2.sub' (integrable_const _)⟩
    obtain ⟨ha,hb⟩ := finite_choice hm hf (g := g) (μ := inputs c.Λ)
      (fun v => (hg v).meas) (fun v => (hg v).int)
    exact ⟨ha,hb⟩
  exact (hh.div c.β).sub (c.nodeValue_regular _ _)

theorem node_shift (ω : Inputs) :
    c.node l.P (finish l.T l.j) ω = (c.node l.P 0 (Road.shift f.period ω)).shift f.period := by
  rw [h.period,origin,block_one,← c.node_translate,zero_add]

theorem stop_time (ω : Inputs) :
    Road.after (c.node l.P (finish l.T l.j) ω) =
      Road.after (c.node l.P 0 (Road.shift f.period ω)) + f.layers := by
  rw [h.node_shift,Sharp.shift_after]; rfl

theorem area_identity (ω : Inputs) :
    h.rule.chargeAt c.Λ l.cut f.layers ω + h.area (Road.shift f.period ω) =
      h.area ω + costBetween c.Λ ω.1 (l.site ω)
        (Road.after (c.node l.P 0 ω)) (Road.after (c.node l.P (finish l.T l.j) ω)) := by
  have ho : l.cut ≤ l.cut+f.layers := by omega
  have hu : l.cut+f.layers ≤ Road.after (c.node l.P (finish l.T l.j) ω) := by
    rw [h.stop_time]; exact add_le_add_left (l.cut_le _) _
  have hd := after_mono (l.path_walk ω).time
  change _ = costBetween c.Λ ω.1 (l.site ω) l.cut (Road.after (c.node l.P 0 ω)) + _
  rw [← costBetween_add _ _ _ (l.cut_le ω) hd,costBetween_add _ _ _ ho hu]
  congr 1
  · rw [costBetween,add_sub_cancel_left,Int.toNat_natCast]; rfl
  rw [h.stop_time,costBetween,add_sub_add_right_eq_sub,area,← Rule.charge_shift]
  rfl

end Fits

end Link

end
end KPZ.Recovery
