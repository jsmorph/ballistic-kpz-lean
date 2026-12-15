module

public import KPZ.Recovery.Domain

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Penalty Road Local Junction Tests Realize
open scoped Classical
noncomputable section

namespace Link.Fits

variable {c : Setup} {l : Link c} {f : Frame} {ω η : Inputs} {t i k x : ℤ}
  (h : l.Fits f)

include h

theorem positive : 0 < f.layers := by
  rw [h.layers]
  exact Nat.mul_pos (by have := l.large; omega) c.layers

theorem tracks_site (ω : Inputs) (t : ℤ) :
    |(l.site ω t:ℝ)-f.slope*t| ≤ f.radius := by
  obtain ⟨i,_,hv⟩ := l.site_present ω t
  obtain ⟨p,hp,he⟩ := l.trace_source hv
  have := h.tracks hp i
  rw [← he] at this
  exact this

theorem near {p : Point} (hp : p ∈ l.source) (hv : Vertex.site t x ∈ l.trace ω i)
    (hk : |t-k| ≤ 1) : f.Near k (p+l.origin i) := by
  obtain ⟨q,hq,he⟩ := l.trace_source hv
  have he' : t = q.1+(l.origin i).1 := congrArg Prod.fst he
  have hd := abs_le.mp (h.distance hp hq)
  have hl : (1:ℤ) ≤ f.layers := by exact_mod_cast h.positive
  have ht : |((p+l.origin i).1:ℝ)-k| ≤ 3*f.layers := by
    exact_mod_cast (show |(p+l.origin i).1-k| ≤ 3*(f.layers:ℤ) by
      rw [Prod.fst_add,abs_le]
      rw [abs_le] at hk
      omega)
  have hx : |f.slope*(p+l.origin i).1-f.slope*k| ≤ 3*f.space := by
    rw [← mul_sub,abs_mul]
    apply (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans
    rw [mul_left_comm,← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) f.layers),← abs_mul,h.winds]
    exact mul_le_mul_of_nonneg_left h.space (by norm_num)
  constructor
  · linarith only [ht,h.time,Nat.cast_nonneg (α := ℝ) f.layers]
  apply (abs_sub_le _ _ _).trans
  linarith only [h.tracks hp i,hx,h.radius,h.space,abs_nonneg (f.drift:ℝ)]

theorem read (ht : |t-k| ≤ 1) (ht' : |t-(k+1)| ≤ 1)
    (he : ∀ p, f.Support k p → Agree ω η p) : l.site ω t = l.site η t := by
  obtain ⟨i,hi,hv⟩ := l.site_present ω t
  exact (l.read hi hv (fun p hp => he _ ⟨h.near hp hv ht,h.near hp hv ht'⟩)).symm

def rule : Rule f where
  site := l.site
  measurable := l.site_measurable
  steps := l.steps
  tracks := h.tracks_site
  periodic ω t := by
    have he := l.site_add ω t 1
    rw [← h.period] at he
    exact he
  locality ω η k he :=
    ⟨h.read (by simp) (by simp) he,h.read (by simp) (by simp) he⟩

end Link.Fits

end
end KPZ.Recovery
