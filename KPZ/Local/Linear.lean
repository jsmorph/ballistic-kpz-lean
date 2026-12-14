module

public import KPZ.Local.Window

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

variable {f : Frame} {R : ℕ} {a : Point} {l : Label f}
  {ω : Inputs} {u v w : Vertex}

def elapsed (f : Frame) (u v : Vertex) := ((v.height:ℝ)-u.height)/(2*f.layers)

theorem elapsed_nonneg (he : u.height ≤ v.height) : 0 ≤ elapsed f u v :=
  div_nonneg (sub_nonneg.mpr (Int.cast_le.mpr he)) (by positivity)

theorem elapsed_add (f : Frame) (u w v : Vertex) :
    elapsed f u w + elapsed f w v = elapsed f u v := by unfold elapsed; ring

theorem InWindow.between (hu : InWindow f a R u) (hv : InWindow f a R v)
    (hu' : u.height ≤ w.height) (hv' : w.height ≤ v.height) : InWindow f a R w := by
  rw [InWindow,abs_le] at hu hv ⊢
  omega

theorem next_mark_between (hf : 0 < f.layers) (l : Label f) (ω : Inputs)
    (hi : index f a u < index f a v) :
    let w := l.vertex (l.anchor a (index f a u+1)) ω
    u.height < w.height ∧ w.height ≤ v.height := by
  have hp := (index_limits hf a u).2
  have hq := (mul_le_mul_of_nonneg_right (show index f a u+1 ≤ index f a v by omega)
    (by positivity : 0 ≤ 2*(f.layers:ℤ))).trans (index_limits hf a v).1
  change u.height < 2*(l.anchor a (index f a u+1)).1 ∧
    2*(l.anchor a (index f a u+1)).1 ≤ v.height
  rw [l.anchor_time]
  rw [mul_left_comm] at hp hq
  omega

private theorem linear_piece (hf : 0 < f.layers) (Λ : ℕ) (r : Rule f)
    (hu : Through ((l.route a).site ω) u)
    (hv : l.Visits (l.anchor a (index f a u)) ω v)
    (he : u.height ≤ v.height) (ha : InWindow f a R u)
    (hg : GAt Λ r l (l.anchor a (index f a u)) v ω = localValue Λ r l a v ω) :
    ∃ q, Along Λ ω.1 ((l.route a).site ω) u v q ∧
      |q-localValue Λ r l a v ω+localValue Λ r l a u ω| ≤ elapsed f u v * expense Λ r l a R ω := by
  obtain ⟨q,hq,hq'⟩ := (Label.visit_index hf hu).along hv he Λ r
  rw [l.route_anchor] at hq
  have ht : fraction f (l.anchor a (index f a u)) v -
      fraction f (l.anchor a (index f a u)) u = elapsed f u v := by
    unfold fraction elapsed
    ring
  refine ⟨q,hq,?_⟩
  rw [hg,ht] at hq'
  change |q-localValue Λ r l a v ω+GAt Λ r l (l.anchor a (index f a u)) u ω| ≤ _
  rw [hq',abs_mul,abs_of_nonneg (elapsed_nonneg he)]
  exact mul_le_mul_of_nonneg_left (bill_le_expense Λ r l a (index_mem hf ha) ω)
    (elapsed_nonneg he)

theorem linear_window (hf : 0 < f.layers) (Λ : ℕ) (r : Rule f)
    (hu : Through ((l.route a).site ω) u) (hv : Through ((l.route a).site ω) v)
    (he : u.height ≤ v.height) (ha : InWindow f a R u) (hb : InWindow f a R v) :
    ∃ q, Along Λ ω.1 ((l.route a).site ω) u v q ∧
      |q-localValue Λ r l a v ω+localValue Λ r l a u ω| ≤ elapsed f u v * expense Λ r l a R ω := by
  generalize hd : (v.height-u.height).toNat = d
  induction d using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    rcases (index_monotone hf a he).eq_or_lt with hi|hi
    · exact linear_piece hf Λ r hu (hi.symm ▸ Label.visit_index hf hv) he ha (by rw [hi]; rfl)
    let w := l.vertex (l.anchor a (index f a u+1)) ω
    obtain ⟨hp,hq⟩ := next_mark_between hf l ω hi
    have hw : l.Visits (l.anchor a (index f a u)) ω w := by
      unfold w
      rw [l.anchor_succ]
      exact l.visits_last _ _
    have hg : GAt Λ r l (l.anchor a (index f a u)) w ω = localValue Λ r l a w ω := by
      unfold w
      rw [localValue_mark hf,l.anchor_succ,GAt_last _ _ _ hf]
    obtain ⟨p,hp',hp''⟩ := linear_piece hf Λ r hu hw hp.le ha hg
    have hx : Through ((l.route a).site ω) w :=
      ((l.visit_iff _ _ _ _).mp hw).1
    have hs : (v.height-w.height).toNat < d := by
      change u.height < w.height at hp
      change w.height ≤ v.height at hq
      omega
    obtain ⟨q,hq',hq''⟩ := ih _ hs hx hq (ha.between hb hp.le hq) rfl
    refine ⟨p+q,hp'.append hq',?_⟩
    rw [show p+q-localValue Λ r l a v ω+localValue Λ r l a u ω =
      (p-localValue Λ r l a w ω+localValue Λ r l a u ω)+
      (q-localValue Λ r l a v ω+localValue Λ r l a w ω) by ring,
      ← elapsed_add f u w v, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hp'' hq'')

end
end KPZ.Local
