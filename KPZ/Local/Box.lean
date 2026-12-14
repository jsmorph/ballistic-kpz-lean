module

public import KPZ.Local.Approximation
public import KPZ.Road.Parallelogram

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

/-- Rectangle in units of the period length and displacement. -/
def box (f : Frame) (a : Point) (R : ℕ) : Set Point :=
  {p | |p.1-a.1| ≤ R*f.layers ∧ |p.2-a.2| ≤ R*f.drift}

def far (f : Frame) (a : Point) : Point := (a.1+200*f.layers,a.2)

variable {f : Frame} {a b p : Point} {R D : ℕ}

theorem box_finite (f : Frame) (a : Point) (R : ℕ) : (box f a R).Finite := by
  refine ((Set.finite_Icc (a.1-R*f.layers) (a.1+R*f.layers)).prod
    (Set.finite_Icc (a.2-R*f.drift) (a.2+R*f.drift))).subset ?_
  simp only [box,Set.subset_def,Set.mem_ofPred_eq,Set.mem_prod,Set.mem_Icc,abs_le]
  intro p h
  omega

theorem box_shift (f : Frame) (a b p : Point) (R : ℕ) :
    p+b ∈ box f (a+b) R ↔ p ∈ box f a R := by
  simp [box]

theorem box_flip (f : Frame) (a p : Point) (R : ℕ) :
    mirror p ∈ box f (mirror a) R ↔ p ∈ box f a R := by
  simp only [box,mirror,Set.mem_ofPred_eq,neg_sub_neg,abs_sub_comm p.2]

theorem box_add (hb : b ∈ box f a R) (hp : p ∈ box f b D) : p ∈ box f a (R+D) := by
  simp only [box,Set.mem_ofPred_eq,Nat.cast_add,add_mul,abs_le] at *
  omega

theorem box_symm (hb : b ∈ box f a R) : a ∈ box f b R :=
  ⟨(abs_sub_comm _ _).le.trans hb.1,(abs_sub_comm _ _).le.trans hb.2⟩

theorem box_one (hb : b ∈ box f a 1) :
    |b.1-a.1| ≤ f.layers ∧ |b.2-a.2| ≤ f.drift := by
  simpa [box] using hb

theorem mem_box (hd : 0 ≤ f.drift) (a : Point) (R : ℕ) : a ∈ box f a R := by
  simp only [box,Set.mem_ofPred_eq,sub_self,abs_zero]
  exact ⟨by positivity,by positivity⟩

theorem box_mono (hd : 0 ≤ f.drift) (h : R ≤ D) : box f a R ⊆ box f a D := by
  intro p hp
  have he : (R:ℤ) ≤ D := by exact_mod_cast h
  exact ⟨hp.1.trans (mul_le_mul_of_nonneg_right he (by positivity)),
    hp.2.trans (mul_le_mul_of_nonneg_right he hd)⟩

theorem far_add (f : Frame) (a b : Point) : far f a + b = far f (a+b) := by
  ext <;> simp [far]
  ring

theorem far_near (hb : b ∈ box f a 1) : far f b ∈ box f (far f a) 1 := by
  simpa [box,far] using hb

theorem far_outside (ht : 0 < f.layers) (a : Point) :
    box f (far f a) 40 ⊆ (box f a 100)ᶜ := by
  intro p hp h
  have h₁ := hp.1
  have h₂ := h.1
  simp only [far,Nat.cast_ofNat,abs_le] at h₁ h₂
  omega

theorem far_box_disjoint (ht : 0 < f.layers) (a : Point) :
    Disjoint (box f (far f a) 40) (box f a 100) :=
  Set.disjoint_left.mpr fun _ hp ha => far_outside ht a hp ha

theorem box_step {d : ℕ} (hd : 0 ≤ f.drift) (h : b ∈ box f a (d+1)) :
    ∃ c, c ∈ box f a 1 ∧ b ∈ box f c d := by
  let t := max (a.1-f.layers) (min (a.1+f.layers) b.1)
  let x := max (a.2-f.drift) (min (a.2+f.drift) b.2)
  refine ⟨(t,x),?_⟩
  simp only [box,Set.mem_ofPred_eq,t,x,Nat.cast_add,Nat.cast_one,add_mul,one_mul,abs_le] at h ⊢
  have h₁ : 0 ≤ (d:ℤ)*f.layers := by positivity
  have h₂ : 0 ≤ (d:ℤ)*f.drift := by positivity
  omega

end
end KPZ.Local
