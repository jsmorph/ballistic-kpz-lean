module

public import KPZ.RealMotion.Scale

@[expose] public section

namespace KPZ.RealMotion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Intervals Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {a b c d e u v r z x y q p ε η δ A B M D H C R : ℝ} {t h n : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ}

variable {α f Δ : ℝ} {T : ℝ≥0}

structure Window (T : ℝ≥0) (α : ℝ) (n : ℝ≥0) (a d : ℝ) (i : ℤ) : Prop
    extends Slab Set.univ (T*n) a d where
  gap : α*n ≤ d-a
  initial : Near n T i

def Admissible (T : ℝ≥0) (α : ℝ) (n : ℝ≥0) (a d : ℝ) (i o : ℤ) (ρ : Timeline) :=
  Window T α n a d i ∧ reaches false (ρ (a,d)) i o ∧
    (Near n T o ∨ passage a d i o ρ ≤ passage a d i i ρ + beta n)

def size (T : ℝ≥0) (α : ℝ) := max (T:ℝ) ((T:ℝ)/α)

private theorem promote (hT : 1 ≤ T) (hn : 0 < n) (hi : Near n T i) :
    Near (T*n) (size T α) i :=
  hi.trans (mul_le_mul (le_max_left _ _)
    (spatialWidth_mono hn (le_mul_of_one_le_left hn.le hT))
    (spatialWidth_pos hn).le (T.coe_nonneg.trans (le_max_left _ _)))

theorem Window.long (h : Window T α n a d i) (hα : 0 < α) :
    ((T*n:ℝ≥0):ℝ) ≤ size T α * (d-a) := by
  calc
    _ = (T:ℝ)/α*(α*n) := by rw [NNReal.coe_mul]; field_simp
    _ ≤ _ := mul_le_mul (le_max_right _ _) h.gap (by positivity)
      (T.coe_nonneg.trans (le_max_left _ _))

theorem Window.fixed (h : Window T α n a d i) (hT : 1 ≤ T) (hα : 0 < α)
    (hn : 0 < n) (ho : Near n T o) :
    Compact Set.univ (T*n) (size T α) a d i o :=
  ⟨h.toSlab,h.long hα,promote hT hn h.initial,promote hT hn ho⟩

theorem Admissible.problem (h : Admissible T α n a d i o ρ)
    (hT : 1 ≤ T) (hα : 0 < α) (hn : 0 < n) :
    Problem Set.univ (T*n) (size T α) a d i o ρ := by
  obtain ⟨hw,hp,ho|ho⟩ := h
  · exact Problem.fixed (hw.fixed hT hα hn ho) hp
  apply Problem.free hw.toSlab (hw.long hα) (promote hT hn hw.initial) hp
  have hβ := beta_mono hn (le_mul_of_one_le_left hn.le hT)
  linarith only [hβ,ho,beta_pos n]

/-- The bounds apply to any allowed cost y of the portion, including
nonoptimal portions of near-minimizing paths. -/
structure Piece (a d e f : ℝ) (i o j k : ℤ) (y Δ : ℝ) (ρ : Timeline) : Prop where
  time : e < f
  before : Route a e i j ρ
  path : reaches false (ρ (e,f)) j k
  after : Route f d k o ρ
  minimum : passage e f j k ρ ≤ y
  budget : passage a e i j ρ + y + passage f d k o ρ ≤ passage a d i o ρ + Δ

theorem Piece.portion (h : Piece a d e f i o j k y Δ ρ) :
    Portion Set.univ a d e f i o j k Δ ρ :=
  ⟨Set.mem_univ _,Set.mem_univ _,h.time,h.before,h.path,h.after,by
    linarith only [h.minimum,h.budget]⟩

end
end KPZ.RealMotion
