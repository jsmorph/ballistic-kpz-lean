module

public import KPZ.Trials.Speed

@[expose] public section

namespace KPZ.Trials

open MeasureTheory Filter Set Penalty Road Local Junction Tests Activation
open scoped Classical
noncomputable section

variable {c : Setup} {J P T D R r t k m : ℕ} {ω : Inputs} {x y z : Point} {a b u v : ℝ}

variable {F : Filter ℕ} {C : ℕ → Setup} {p : ℝ}
variable {w : Fin k → Point} {H : ℕ}
variable {j : ℤ} {ε s s' : ℝ}
variable {L : ℕ}

def middle (c : Setup) (t H : ℕ) :=
  box c.f (c.base 0) H ∩ {p : Point | (t:ℤ)*c.f.layers ≤ 4*p.1 ∧
    4*p.1 ≤ 3*((t:ℤ)*c.f.layers)}

theorem finite_middle (c : Setup) (t H : ℕ) : (middle c t H).Finite :=
  (box_finite _ _ _).subset inter_subset_left

theorem Tolerance.narrow (h : Tolerance k v b ε) : ε ≤ 1/24 := by
  linarith only [h.small,gap_small k]

theorem Close.central (h : Close ε t j s x) (hs : 1/3 ≤ s ∧ s ≤ 2/3) (he : ε ≤ 1/24)
    (hd : (D:ℝ) ≤ ε*t) :
    (t:ℤ) ≤ 4*(x.1-D) ∧ 4*(x.1+D) ≤ 3*(t:ℤ) := by
  have ht := Nat.cast_nonneg (α := ℝ) t
  have hm := mul_le_mul_of_nonneg_right he ht
  have hl := mul_le_mul_of_nonneg_right hs.1 ht
  have hu := mul_le_mul_of_nonneg_right hs.2 ht
  have hx : (t:ℝ) ≤ 4*((x.1:ℝ)-D) ∧ 4*((x.1:ℝ)+D) ≤ 3*(t:ℝ) := by
    constructor <;> linarith only [hd,hl,hu,hm,abs_le.mp h.time]
  exact_mod_cast hx

theorem Close.distance (h : Close ε t j s x) (hs : 1/3 ≤ s ∧ s ≤ 2/3)
    (he : ε ≤ 1/24) (hv : 0 ≤ v) (hj : |(j:ℝ)| ≤ v*t) (hl : v+1 ≤ L) :
    Lattice.distance 0 x ≤ L*t := by
  have ht := Nat.cast_nonneg (α := ℝ) t
  have hh : |s*(j:ℝ)| ≤ |(j:ℝ)| := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ s)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have hm := mul_le_mul_of_nonneg_right he ht
  have h₁ := mul_le_mul_of_nonneg_right hs.1 ht
  have h₂ := mul_le_mul_of_nonneg_right hs.2 ht
  have h₃ := mul_le_mul_of_nonneg_right hl ht
  have h₄ := mul_nonneg hv ht
  have hx : |(x.1:ℝ)| ≤ L*t := by
    rw [abs_le]
    constructor <;> linarith only [ht,hm,h₁,h₂,h₃,h₄,abs_le.mp h.time]
  have hy : |(x.2:ℝ)| ≤ L*t := by
    rw [abs_le]
    constructor <;> linarith only [ht,hm,hh.trans hj,h₃,abs_le.mp h.space,abs_le.mp (hh.trans hj)]
  rw [distance_bounds,Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero]
  exact_mod_cast And.intro hx hy

theorem Placed.fits (h : Placed ε t j w) (he : Tolerance k v b ε)
    (hv : 0 ≤ v) (hb : v < b) (hj : |(j:ℝ)| ≤ v*t) (hl : v+1 ≤ L)
    (hd : (D:ℝ) ≤ ε*t) (R : ℕ) :
    Fits D R ((L+R+1)*t) w (finish t j) := by
  have ht : 2*D ≤ t := by
    have he' : 2*(D:ℝ) ≤ t := by
      linarith [mul_le_mul_of_nonneg_right he.narrow (Nat.cast_nonneg (α := ℝ) t)]
    exact_mod_cast he'
  have hd' (i) := (h i).distance (slot_bounds i) he.narrow hv hj hl
  constructor
  · intro i
    have hc := h.course he hv hb hj hd hd
    have hs := hc.duration_le i
    rw [show (finish t j).1.toNat = t by simp [finish]] at hs
    have ha : Lattice.distance 0 (start D w i) ≤ L*t+D := by
      cases i using Fin.cases with
      | zero => simp [Lattice.distance]
      | succ i =>
        have hi := distance_bounds.mp (hd' i)
        rw [start_next,distance_bounds]
        simp only [future,Nat.cast_add,abs_le] at hi ⊢
        omega
    rw [add_mul,add_mul]
    have := Nat.mul_le_mul_left R hs
    omega
  · intro i
    rw [add_mul,add_mul]
    have := hd' i
    omega

theorem inside_middle (c : Setup) (hx : Lattice.distance 0 x + savingRadius P T ≤ H)
    (ht : (t:ℤ) ≤ 4*(x.1-savingRadius P T) ∧ 4*(x.1+savingRadius P T) ≤ 3*(t:ℤ)) :
    support c P T x ⊆ middle c t H := by
  intro q hq
  refine ⟨box_mono c.drift.le hx (box_add (c.base_near.mpr (le_refl _)) hq),?_⟩
  have hl := mul_le_mul_of_nonneg_right ht.1 (Int.natCast_nonneg c.f.layers)
  have hu := mul_le_mul_of_nonneg_right ht.2 (Int.natCast_nonneg c.f.layers)
  have h₁ := abs_le.mp hq.1
  simp only [Setup.base,mul_assoc,sub_mul,add_mul] at h₁ hl hu
  simp only [mem_ofPred_eq]
  omega

theorem Placed.inside (h : Placed ε t j w) (he : Tolerance k v b ε)
    (hd : (pad P T:ℝ) ≤ ε*t) (hf : Fits (pad P T) R H w (finish t j)) (c : Setup) (i : Fin k) :
    support c P T (w i) ⊆ middle c t H := by
  have h₀ := pad_large P T
  have hr : savingRadius P T ≤ pad P T := by omega
  apply inside_middle
  · have := hf.centers i
    omega
  exact (h i).central (slot_bounds i) he.narrow ((Nat.cast_le.mpr hr).trans hd)

end
end KPZ.Trials
