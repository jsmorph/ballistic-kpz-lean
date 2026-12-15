module

public import KPZ.Matching.Label

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {A : World N} {m : Bool}

namespace Scale

def sign (T : Scale) (m : Bool) : ℤ := if m then ↑⌊T.W⌋₊ else -↑⌊T.W⌋₊

theorem sign_le (T : Scale) (m : Bool) : |(T.sign m:ℝ)| ≤ T.W := by
  cases m <;> simp [sign,Nat.floor_le T.W_pos.le]

theorem sign_gap (T : Scale) : (T.sign false:ℝ)+T.W ≤ T.sign true := by
  have h : 1 ≤ ⌊T.W⌋₊ := Nat.le_floor (by simpa using T.wide)
  have h' : 1 ≤ (⌊T.W⌋₊:ℝ) := by exact_mod_cast h
  simp only [sign,Bool.false_eq_true,↓reduceIte,Int.cast_neg,Int.cast_natCast]
  linarith only [h',Nat.lt_floor_add_one T.W]

theorem sign_order (T : Scale) :
    (T.sign false:ℝ)+T.δ*T.W ≤ T.sign true :=
  (add_le_add le_rfl (mul_le_of_le_one_left T.W_pos.le T.δ_le)).trans T.sign_gap

theorem dc (T : Scale) : T.M ≤ T.B-1 := by unfold B; linarith only [T.M_le]

theorem sign_mem (T : Scale) (m : Bool) : NearZero T.r (T.B-1) (T.sign m) :=
  (T.sign_le m).trans (le_mul_of_one_le_left T.W_pos.le (by linarith only [T.M_le,T.dc]))

theorem origin (T : Scale) : NearZero T.r (T.B-1) 0 :=
  (Seed.site_near false).mono T.pos (by linarith only [T.M_le,T.dc])

theorem offset (T : Scale) {g : ℝ} (h : |g| ≤ T.M*T.Z) :
    |g/T.Z| ≤ T.B-1 := by
  rw [abs_div,abs_of_pos T.Z_pos,div_le_iff₀ T.Z_pos]
  exact h.trans (mul_le_mul_of_nonneg_right T.dc T.Z_pos.le)

end Scale

def lines : Row → Type
  | .negOuter | .negInner => Bool
  | .posInner | .posOuter => Unit

namespace Seed

variable (P : Seed T A)

def entry (m : Bool) := P.inlet m T.m2 (by linarith only [T.real_pos])
  (by linarith only [T.real_pos])

def exit (m : Bool) := P.inlet m T.mHalf (by linarith only [T.real_pos])
  (by linarith only [T.real_pos])

def lower := P.outlet T.pHalf le_rfl (by linarith only [T.real_pos])

def upper := P.outlet T.p2 (by linarith only [T.real_pos]) (by linarith only [T.real_pos])

theorem entry_gap : ((P.entry false).pos:ℝ)+T.δ*T.W ≤ (P.entry true).pos :=
  (P.entry false).separate (P.entry true) (by linarith only [T.real_pos])

theorem exit_gap : ((P.exit false).pos:ℝ)+T.δ*T.W ≤ (P.exit true).pos :=
  (P.exit false).separate (P.exit true) le_rfl

def firstData : Data Bool T.r (T.B-1) T.δ where
  start i := (P.entry i).pos
  stop := T.sign
  offset i := -(P.entry i).gain/T.Z
  start_le i := (P.entry i).site_bound.mono T.pos T.dc
  stop_le := T.sign_mem
  offset_le i := T.offset (by rw [abs_neg]; exact (P.entry i).bounded.2)
  order i j h := by
    cases i <;> cases j
    · contradiction
    · exact .inl ⟨P.entry_gap,T.sign_order⟩
    · exact .inr ⟨P.entry_gap,T.sign_order⟩
    · contradiction

def secondData : Data Bool T.r (T.B-1) T.δ where
  start := T.sign
  stop i := (P.exit i).pos
  offset i := (P.exit i).gain/T.Z
  start_le := T.sign_mem
  stop_le i := (P.exit i).site_bound.mono T.pos T.dc
  offset_le i := T.offset (P.exit i).bounded.2
  order i j h := by
    cases i <;> cases j
    · contradiction
    · exact .inl ⟨T.sign_order,P.exit_gap⟩
    · exact .inr ⟨T.sign_order,P.exit_gap⟩
    · contradiction

def thirdData : Data Unit T.r (T.B-1) T.δ where
  start _ := P.lower.pos
  stop _ := 0
  offset _ := P.lower.gain/T.Z
  start_le _ := P.lower.site_bound.mono T.pos T.dc
  stop_le _ := T.origin
  offset_le _ := T.offset P.lower.bounded.2
  order _ _ h := (h (Subsingleton.elim _ _)).elim

def fourthData : Data Unit T.r (T.B-1) T.δ where
  start _ := 0
  stop _ := P.upper.pos
  offset _ := -P.upper.gain/T.Z
  start_le _ := T.origin
  stop_le _ := P.upper.site_bound.mono T.pos T.dc
  offset_le _ := T.offset (by rw [abs_neg]; exact P.upper.bounded.2)
  order _ _ h := (h (Subsingleton.elim _ _)).elim

def data : ∀ i : Row, Data (lines i) T.r (T.B-1) T.δ
  | .negOuter => P.firstData
  | .negInner => P.secondData
  | .posInner => P.thirdData
  | .posOuter => P.fourthData

end Seed

end
end KPZ.Matching
