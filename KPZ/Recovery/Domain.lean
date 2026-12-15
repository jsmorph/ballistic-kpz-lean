module

public import KPZ.Recovery.Read

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Penalty Road Local Junction Tests Realize
open scoped Classical
noncomputable section

open Sharp.Output

namespace Link

variable {c : Setup} (l : Link c) {ω η : Inputs} {i k t x y : ℤ}

def source := domain c l.P l.T l.j l.S

theorem path_source {v : Vertex} (hv : v ∈ c.node l.P 0 ω :: l.path ω) :
    cell v ∈ l.source := by
  have hm : 31006 ≤ nodeRadius l.P := by unfold nodeRadius Junction.radius; omega
  have ha := domain_initial (T := l.T) (j := l.j) (S := l.S)
    (box_mono c.drift.le hm (c.node_near l.P 0 ω))
  have hb := domain_final (S := l.S)
    (box_mono c.drift.le hm (c.node_near l.P (finish l.T l.j) ω))
  obtain ⟨_,_,_,_,_,_,hl,hr⟩ := (l.path_walk ω).split hv
  exact ⟨⟨ha.1.1.trans (cell_mono hl.time),(cell_mono hr.time).trans hb.1.2⟩,
    .inr ⟨v,(l.cheap ω).1.2 v hv,rfl⟩⟩

theorem trace_source (hv : Vertex.site t x ∈ l.trace ω i) :
    ∃ p ∈ l.source, (t,x) = p+l.origin i := by
  rw [trace_eq] at hv
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hv
  exact ⟨cell v,l.path_source hv,by rw [← cell_shift,he]; rfl⟩

structure Fits (f : Frame) : Prop where
  period : f.period = l.origin 1
  winds : f.slope*f.layers = f.drift
  room : 2*nodeRadius l.P ≤ l.T
  time : (f.layers:ℝ) ≤ 2*f.time
  space : |(f.drift:ℝ)| ≤ f.space
  radius : f.radius ≤ f.space
  track : ∀ p ∈ l.source, |(p.2:ℝ)-f.slope*p.1| ≤ f.radius

namespace Fits

variable {l : Link c} {f : Frame} (h : l.Fits f)
include h

theorem layers : f.layers = l.T*c.f.layers := by
  have hh := congrArg Prod.fst h.period
  simp only [Frame.period,origin,block_one,Setup.base,finish] at hh
  exact_mod_cast hh

theorem shift (i : ℤ) : f.slope*(l.origin i).1 = (l.origin i).2 := by
  have hh := h.winds
  rw [h.layers] at hh
  have hd : f.drift = (l.origin 1).2 := congrArg Prod.snd h.period
  rw [hd] at hh
  simp only [origin,Setup.base,block,one_mul,Int.cast_mul,Int.cast_natCast,Nat.cast_mul] at hh ⊢
  linarith only [congrArg (fun x => (i:ℝ)*x) hh]

theorem tracks {p : Point} (hp : p ∈ l.source) (i : ℤ) :
    |((p+l.origin i).2:ℝ)-f.slope*(p+l.origin i).1| ≤ f.radius := by
  simp only [Prod.snd_add,Prod.fst_add,Int.cast_add,mul_add,h.shift,add_sub_add_right_eq_sub]
  exact h.track _ hp

theorem distance {p q : Point} (hp : p ∈ l.source) (hq : q ∈ l.source) :
    |p.1-q.1| ≤ 2*(f.layers:ℤ) := by
  have hr : 2*(nodeRadius l.P:ℤ) ≤ l.T := by exact_mod_cast h.room
  have hh := mul_le_mul_of_nonneg_right hr (Int.natCast_nonneg c.f.layers)
  have h₁ := hp.1
  have h₂ := hq.1
  simp only [slab,mem_ofPred_eq] at h₁ h₂
  rw [h.layers,Nat.cast_mul,abs_le]
  rw [mul_assoc] at hh
  omega

end Fits

end Link

end
end KPZ.Recovery
