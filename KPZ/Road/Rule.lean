module

public import KPZ.Road.Frame

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

def Frame.Near (f : Frame) (j : ℤ) (p : Point) : Prop :=
  |(p.1:ℝ)-j| ≤ 10*f.time ∧ |(p.2:ℝ)-f.slope*j| ≤ 10*f.space

def Frame.Support (f : Frame) (j : ℤ) (p : Point) : Prop := f.Near j p ∧ f.Near (j+1) p

/-- A two-sided road with stays replacing any returns through a crossing. -/
structure Rule (f : Frame) where
  site : Inputs → ℤ → ℤ
  measurable : ∀ j, Measurable (fun ω => site ω j)
  steps : ∀ ω j, |site ω (j+1) - site ω j| ≤ 1
  tracks : ∀ ω j, |(site ω j:ℝ) - f.slope*j| ≤ f.radius
  periodic : ∀ ω j, site ω (j+f.layers) = site (shift f.period ω) j + f.drift
  locality : ∀ ω ω' j, (∀ p, f.Support j p → Agree ω ω' p) →
    site ω j = site ω' j ∧ site ω (j+1) = site ω' (j+1)

variable {f : Frame} {k : ℕ}

theorem Frame.near_flip (f : Frame) (j : ℤ) (p : Point) :
    f.flip.Near j (mirror p) ↔ f.Near j p := by
  simp only [Near,flip,mirror,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm (f.slope*j)]

theorem Frame.near_mul (hk : 0 < k) {j : ℤ} {p : Point} (h : f.Near j p) :
    (f.mul k).Near j p := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := (abs_nonneg _).trans h.1
  have h₂ := (abs_nonneg _).trans h.2
  simp only [Near,mul]
  constructor
  · linarith [h.1,mul_le_mul_of_nonneg_right hk' h₁]
  · linarith [h.2,mul_le_mul_of_nonneg_right hk' h₂]

theorem Rule.finite_sites (r : Rule f) (j : ℤ) : (Set.range (fun ω => r.site ω j)).Finite := by
  apply (Set.finite_Icc ⌈f.slope*j-f.radius⌉ ⌊f.slope*j+f.radius⌋).subset
  rintro _ ⟨ω,rfl⟩
  rw [Set.mem_Icc,Int.ceil_le,Int.le_floor]
  have h := abs_le.mp (r.tracks ω j)
  constructor <;> linarith

def Rule.flip (r : Rule f) : Rule f.flip where
  site ω j := -r.site (Road.flip ω) j
  measurable j := ((r.measurable j).comp (flip_law 0).measurable).neg
  steps ω j := by
    rw [neg_sub_neg,abs_sub_comm]
    exact r.steps _ _
  tracks ω j := by
    simp only [Frame.flip,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm (f.slope*j)]
    exact r.tracks _ _
  periodic ω j := by
    rw [Frame.flip_period,flip_shift,show mirror (mirror f.period) = f.period by
      ext <;> simp [mirror]]
    change -r.site (Road.flip ω) (j+f.layers) = _ + -f.drift
    rw [r.periodic,neg_add]
  locality ω ω' j h := by
    have he := r.locality (Road.flip ω) (Road.flip ω') j (fun p hp => by
      rw [agree_flip]
      exact h _ ⟨(f.near_flip _ _).mpr hp.1,(f.near_flip _ _).mpr hp.2⟩)
    exact ⟨congrArg Neg.neg he.1,congrArg Neg.neg he.2⟩

theorem Rule.periodic_mul (r : Rule f) (ω : Inputs) (j : ℤ) (k : ℕ) :
    r.site ω (j+k*f.layers) = r.site (shift (k • f.period) ω) j + k*f.drift := by
  induction k generalizing ω with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,r.periodic,ih,shift_shift,succ_nsmul,
      add_mul,one_mul,add_assoc]

def Rule.mul (r : Rule f) (hk : 0 < k) : Rule (f.mul k) where
  site := r.site
  measurable := r.measurable
  steps := r.steps
  tracks ω j := by
    have ht := r.tracks ω j
    exact ht.trans (le_mul_of_one_le_left ((abs_nonneg _).trans ht) (by exact_mod_cast hk))
  periodic ω j := by
    rw [Frame.mul_period]
    simp only [Frame.mul,Nat.cast_mul]
    exact r.periodic_mul _ _ _
  locality ω ω' j h := r.locality _ _ _ fun p hp =>
    h p ⟨Frame.near_mul hk hp.1,Frame.near_mul hk hp.2⟩

theorem slope_floor_step {c : ℝ} (h : |c| ≤ 1) (j : ℤ) :
    |⌊c*↑(j+1)⌋ - ⌊c*j⌋| ≤ 1 := by
  have h₁ : c*↑(j+1) ≤ c*j+1 := by
    rw [Int.cast_add,Int.cast_one]
    linarith [(abs_le.mp h).2]
  have h₂ : c*j ≤ c*↑(j+1)+1 := by
    rw [Int.cast_add,Int.cast_one]
    linarith [(abs_le.mp h).1]
  have hu := Int.floor_mono h₁
  have hl := Int.floor_mono h₂
  rw [Int.floor_add_one] at hu hl
  rw [abs_le]
  omega

def direct (f : Frame) (hw : f.slope * f.layers = f.drift) (hs : |f.slope| ≤ 1)
    (hr : 1 ≤ f.radius) : Rule f where
  site _ j := ⌊f.slope*j⌋
  measurable _ := measurable_const
  steps _ j := slope_floor_step hs j
  tracks _ j := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (f.slope*j),Int.lt_floor_add_one (f.slope*j)]
  periodic _ j := by
    rw [Int.cast_add,Int.cast_natCast,mul_add,hw,Int.floor_add_intCast]
  locality _ _ _ _ := ⟨rfl,rfl⟩

end
end KPZ.Road
