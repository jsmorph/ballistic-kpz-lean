module

public import KPZ.EnvelopeBoxes.Refinement

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

variable {r : ℝ≥0} {k T : ℝ} {i n : ℕ}

abbrev Index (k T : ℝ) := Fin (timeCount k T)

def spacing (r : ℝ≥0) := ⌈(r:ℝ)/8⌉₊

def tick (r : ℝ≥0) (p : Index k T) := p.val * spacing r

theorem Refines.spacing_bounds (h : Refines k t r a) :
    (r:ℝ)/8 ≤ spacing r ∧ (spacing r:ℝ) ≤ 3/16*r :=
  ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity : 0 ≤ (r:ℝ)/8)).le.trans
    (by linarith only [h.minimum])⟩

theorem Refines.spacing_pos (h : Refines k t r a) : 0 < spacing r :=
  Nat.cast_pos (α := ℝ) |>.mp ((div_pos h.fine.time (by norm_num)).trans_le h.spacing_bounds.1)

theorem Refines.index (h : Refines k t r a) (hj : (i*spacing r:ℕ) ≤ (T+2)*t) :
    ∃ p : Index k T, tick r p = i * spacing r := by
  rw [Nat.cast_mul,h.ratio] at hj
  have hi : (i:ℝ) ≤ 8*k*(T+2) := by
    apply le_of_mul_le_mul_right _ h.fine.time
    linarith only [hj,mul_le_mul_of_nonneg_left h.spacing_bounds.1
      (Nat.cast_nonneg (α := ℝ) i)]
  exact ⟨⟨i,Nat.lt_succ_of_le (Nat.le_floor hi)⟩,rfl⟩

theorem Refines.start (h : Refines k t r a) (hT : 1 ≤ T) (hi : (i:ℝ) ≤ T*t) :
    ∃ p : Index k T, ∃ l : ℕ, i = tick r p + l ∧ (l:ℝ) ≤ T*r := by
  let d := spacing r
  have hp := Nat.div_mul_le_self i d
  obtain ⟨p,hp'⟩ := h.index ((Nat.cast_le (α := ℝ) |>.mpr hp).trans
    (by linarith only [hi,t.coe_nonneg] : (i:ℝ) ≤ (T+2)*t))
  refine ⟨p,i%d,?_,?_⟩
  · rw [hp',Nat.div_add_mod' i d]
  apply (Nat.cast_lt.mpr (Nat.mod_lt i h.spacing_pos)).le.trans
  exact h.spacing_bounds.2.trans (mul_le_mul_of_nonneg_right (by linarith) r.coe_nonneg)

structure Cut (r : ℝ≥0) (k T : ℝ) (i n : ℕ) where
  p : Index k T
  q : Index k T
  left : ℕ
  middle : ℕ
  right : ℕ
  begins : i + left = tick r p
  ends : tick r p + middle = tick r q
  total : left + middle + right = n
  left_lower : (r:ℝ) ≤ 4*left
  left_upper : (left:ℝ) ≤ r
  right_lower : (r:ℝ) ≤ 4*right
  right_upper : (right:ℝ) ≤ r
  center : (r:ℝ) ≤ 2*middle

theorem Refines.divide (h : Refines k t r a) (hi : (i:ℝ) ≤ T*t)
    (hn : (n:ℝ) ≤ 2*t) (hl : 2*(r:ℝ) < n) : Nonempty (Cut r k T i n) := by
  let d := spacing r
  let P := i/d + 4
  let Q := (i+n)/d - 3
  have hs : 0 < d := h.spacing_pos
  have hd : (d:ℝ) ≤ 3/16*r := h.spacing_bounds.2
  have hj : 4*d ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hl,hd,h.minimum]
  have h₁ : i+3*d ≤ P*d ∧ P*d ≤ i+4*d := by
    have hu := Nat.div_add_mod' i d
    have hv := Nat.mod_lt i hs
    unfold P
    rw [Nat.add_mul]
    omega
  have h₂ : Q*d+3*d ≤ i+n ∧ i+n ≤ Q*d+4*d := by
    have hu := Nat.div_add_mod' (i+n) d
    have hv := Nat.mod_lt (i+n) hs
    have hq : 3 ≤ (i+n)/d := (Nat.le_div_iff_mul_le hs).mpr (by omega)
    unfold Q
    rw [Nat.sub_mul]
    have hh := Nat.mul_le_mul_right d hq
    omega
  have h₃ : 8*d ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hl,hd,h.minimum]
  have ht : ((i+n:ℕ):ℝ) ≤ (T+2)*t := by push_cast;linarith
  obtain ⟨p,hp⟩ := h.index ((Nat.cast_le.mpr (show P*d ≤ i+n by omega)).trans ht)
  obtain ⟨q,hq⟩ := h.index ((Nat.cast_le.mpr (show Q*d ≤ i+n by omega)).trans ht)
  change tick r p = P*d at hp
  change tick r q = Q*d at hq
  let L := P*d-i
  let M := Q*d-P*d
  let R := i+n-Q*d
  have hL : 3*(d:ℝ) ≤ L ∧ (L:ℝ) ≤ 4*d := by
    exact_mod_cast (show 3*d ≤ L ∧ L ≤ 4*d by unfold L;omega)
  have hR : 3*(d:ℝ) ≤ R ∧ (R:ℝ) ≤ 4*d := by
    exact_mod_cast (show 3*d ≤ R ∧ R ≤ 4*d by unfold R;omega)
  have hM : L + M + R = n := by unfold L M R;omega
  have hn' : (L:ℝ)+M+R=n := by exact_mod_cast hM
  have hd' : (r:ℝ)/8 ≤ d := h.spacing_bounds.1
  refine ⟨p,q,L,M,R,by rw [hp]; unfold L;omega,
    by rw [hp,hq];unfold M;omega,hM,?_,?_,?_,?_,?_⟩ <;>
    linarith only [hL.1,hL.2,hR.1,hR.2,hd,hd',hn',hl,h.minimum]

end
end KPZ.EnvelopeBoxes
