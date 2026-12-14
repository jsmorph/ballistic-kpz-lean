module

public import KPZ.Junction.Hop

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

def Cone (z y : Point) : Prop := |y.2-z.2| ≤ y.1-z.1

def Ahead (z y : Point) : Prop := Cone z y ∧ z.1 < y.1

inductive Plan (J : ℕ) : Point → Point → List Point → Prop where
  | stop (z : Point) : Plan J z z [z]
  | step {z x y : Point} {w : List Point} (h : Hop J z x) (k : Plan J x y w) :
      Plan J z y (z::w)

variable {z x y a b : Point} {J P : ℕ} {w : List Point}

theorem Cone.refl (z : Point) : Cone z z := by simp [Cone]

theorem Cone.trans (h : Cone z x) (k : Cone x y) : Cone z y := by
  rw [Cone,abs_le] at h k ⊢
  omega

theorem Cone.time (h : Cone z x) : z.1 ≤ x.1 :=
  sub_nonneg.mp ((abs_nonneg _).trans h)

theorem Cone.distance (h : Cone z x) : (Lattice.distance z x:ℤ) = x.1-z.1 := by
  rw [Cone,abs_le] at h
  rw [Lattice.distance]
  omega

theorem Hop.ahead (h : Hop J z x) : Ahead z x := by
  have := h.slack
  have := abs_nonneg (x.2-z.2)
  exact ⟨by unfold Cone; omega,by omega⟩

theorem Ahead.shift (h : Ahead z x) (h₁ : Cone a z) (h₂ : Cone x b) : Ahead a b :=
  ⟨h₁.trans (h.1.trans h₂),h₁.time.trans_lt (h.2.trans_le h₂.time)⟩

theorem cost_of_ahead (h : w.Pairwise Ahead)
    (hs : ∀ x ∈ w, Cone z x) (he : ∀ x ∈ w, Cone x y) (ht : z.1 ≤ y.1) :
    (Lattice.cost z w:ℤ) ≤ y.1-z.1 := by
  induction w generalizing z with
  | nil => exact sub_nonneg.mpr ht
  | cons x w ih =>
    rw [List.pairwise_cons] at h
    have hx := hs x List.mem_cons_self
    have hh := ih h.2 (z := x) (fun t h₁ => (h.1 t h₁).1)
      (fun _ h₁ => he _ (List.mem_cons_of_mem x h₁)) (he x List.mem_cons_self).time
    rw [Lattice.cost,Nat.cast_add,hx.distance]
    omega

theorem valid_of_ahead (h : w.Pairwise Ahead)
    (hs : ∀ x ∈ w, Cone z x) (he : ∀ x ∈ w, Cone x y) (ht : z.1 ≤ y.1) :
    Lattice.Valid z (y.1-z.1).toNat 1 w := by
  have hn : w.Nodup := h.imp (fun hij heq => hij.2.ne (congrArg Prod.fst heq))
  exact ⟨by have := cost_of_ahead h hs he ht; omega,List.nodup_iff_count_le_one.mp hn⟩

namespace Plan

theorem cone (h : Plan J z y w) : Cone z y := by
  induction h with
  | stop => exact Cone.refl _
  | step h _ ih => exact h.ahead.1.trans ih

theorem endpoints (h : Plan J z y w) : z ∈ w ∧ y ∈ w := by
  induction h with
  | stop => simp
  | step _ _ ih => exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ ih.2⟩

theorem between (h : Plan J z y w) (hx : x ∈ w) : Cone z x ∧ Cone x y := by
  induction h with
  | stop =>
    rw [List.mem_singleton] at hx
    subst x
    exact ⟨Cone.refl _,Cone.refl _⟩
  | step h k ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨Cone.refl _,h.ahead.1.trans k.cone⟩
    exact ⟨h.ahead.1.trans (ih hx).1,(ih hx).2⟩

theorem ordered (h : Plan J z y w) : w.Pairwise Ahead := by
  induction h with
  | stop => simp
  | step h k ih =>
    exact List.pairwise_cons.mpr ⟨fun _ hx => h.ahead.shift (Cone.refl _) (k.between hx).1,ih⟩

theorem valid (h : Plan J z y w) : Lattice.Valid z (y.1-z.1).toNat 1 w :=
  valid_of_ahead h.ordered (fun _ hx => (h.between hx).1)
    (fun _ hx => (h.between hx).2) h.cone.time

theorem near (h : Plan J z y w) (hx : x ∈ w) :
    Lattice.distance z x ≤ (y.1-z.1).toNat := by
  obtain ⟨h₁,h₂⟩ := h.between hx
  have := h₁.distance
  have := h₂.time
  omega

end Plan

def Aligned (u b : ℝ) (z : Point) : Prop := |(z.2:ℝ) - (u*z.1+b)| ≤ 1

theorem aligned_hop {u b : ℝ} (hs : 100002 ≤ (1-|u|)*J)
    (hz : Aligned u b z) (hy : Aligned u b y)
    (hl : (J:ℤ) ≤ y.1-z.1) (hu : y.1-z.1 ≤ 2*(J:ℤ)) : Hop J z y := by
  have h₁ : (J:ℝ) ≤ (y.1:ℝ)-z.1 := by exact_mod_cast hl
  have h₂ : 0 ≤ 1-|u| := by
    by_contra! hh
    linarith [mul_nonpos_of_nonpos_of_nonneg hh.le (Nat.cast_nonneg (α := ℝ) J)]
  have h₃ := hs.trans (mul_le_mul_of_nonneg_left h₁ h₂)
  have h₄ : |u*((y.1:ℝ)-z.1)| = |u| * ((y.1:ℝ)-z.1) := by
    rw [abs_mul,abs_of_nonneg ((Nat.cast_nonneg _).trans h₁)]
  have hx : |(y.2:ℝ)-z.2|+100000 ≤ (y.1:ℝ)-z.1 := by
    rw [Aligned,abs_le] at hz hy
    rw [← le_sub_iff_add_le,abs_le]
    have hh := abs_le.mp h₄.le
    constructor <;> linarith
  exact ⟨hl,hu,by exact_mod_cast hx⟩

theorem interpolate {u b : ℝ} (hj : 0 < J) (hs : 100002 ≤ (1-|u|)*J)
    (hz : Aligned u b z) (hy : Aligned u b y) (ht : (J:ℤ) ≤ y.1-z.1) :
    ∃ w, Plan J z y w ∧ ∀ x ∈ w, Aligned u b x := by
  generalize hd : (y.1-z.1).toNat = d
  induction d using Nat.strong_induction_on generalizing z with
  | ind d ih =>
    by_cases he : y.1-z.1 ≤ 2*(J:ℤ)
    · refine ⟨[z,y],.step (aligned_hop hs hz hy ht he) (.stop _),?_⟩
      simp [hz,hy]
    let t := z.1+J
    let x : Point := (t,⌊u*t+b⌋)
    have hx : Aligned u b x := by
      rw [Aligned,abs_le]
      simp only [x]
      constructor <;> linarith [Int.floor_le (u*t+b),Int.lt_floor_add_one (u*t+b)]
    have htx : x.1=z.1+J := rfl
    have hh := aligned_hop hs hz hx (by omega) (by omega)
    obtain ⟨w,hw,hw'⟩ := ih (y.1-x.1).toNat (by omega) hx (by omega) rfl
    refine ⟨z::w,.step hh hw,fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hz
    exact hw' _ ha

theorem plan_interior {ν : ℝ} (hj : 0 < J) (hs : 100002 ≤ (1-ν)*J)
    (ht : (J:ℤ) ≤ y.1-z.1) (hx : |(y.2:ℝ)-z.2| ≤ ν*((y.1:ℝ)-z.1)) :
    ∃ u b w, |u| ≤ ν ∧ (z.2:ℝ) = u*z.1+b ∧ (y.2:ℝ) = u*y.1+b ∧
      Plan J z y w ∧ ∀ x ∈ w, Aligned u b x := by
  have h : (0:ℝ) < (y.1:ℝ)-z.1 :=
    (Nat.cast_pos.mpr hj).trans_le (by exact_mod_cast ht)
  let u := ((y.2:ℝ)-z.2)/((y.1:ℝ)-z.1)
  let b := (z.2:ℝ)-u*z.1
  have hu : |u| ≤ ν := by
    unfold u
    rw [abs_div,abs_of_pos h,div_le_iff₀ h]
    exact hx
  have hv := hs.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hu (1:ℝ))
    (Nat.cast_nonneg J))
  have hz : (z.2:ℝ) = u*z.1+b := by unfold b; ring
  have hy : (y.2:ℝ) = u*y.1+b := by
    have hh : u*((y.1:ℝ)-z.1) = y.2-z.2 := div_mul_cancel₀ _ h.ne'
    unfold b
    linarith
  obtain ⟨w,hw⟩ := interpolate (z := z) (y := y) (b := b) hj hv
    (by rw [Aligned,hz,sub_self,abs_zero]; norm_num)
    (by rw [Aligned,hy,sub_self,abs_zero]; norm_num) ht
  exact ⟨u,b,w,hu,hz,hy,hw⟩

theorem plan_slow (hs : Spacing J P) (ht : (J:ℤ) ≤ y.1-z.1)
    (hx : 2*|y.2-z.2| ≤ y.1-z.1) : ∃ w, Plan J z y w := by
  have hj := hs.large
  have hh : (400000:ℝ) ≤ J := by exact_mod_cast hj
  have hv : (2:ℝ)*|(y.2:ℝ)-z.2| ≤ y.1-z.1 := by exact_mod_cast hx
  obtain ⟨_,_,w,_,_,_,hw,_⟩ := plan_interior (ν := 1/2) (by omega) (by linarith) ht
    (by linarith)
  exact ⟨w,hw⟩

end
end KPZ.Junction
