module

public import KPZ.Junction.Collect

@[expose] public section

namespace KPZ.Narrow

open MeasureTheory Set Filter Penalty Road Local Junction KPZ.Lattice
open scoped Classical
noncomputable section

variable {x y z : Point} {f : Point → ℝ} {w : List Point}
  {c : Setup} {J P T : ℕ} {ω : Inputs} {K A : ℝ}

def Prior (y : Point) (w : List Point) :=
  (∀ x ∈ w, Cone 0 x) ∧ (∀ x ∈ w, Ahead x y) ∧ w.Pairwise Ahead

theorem prior_nil (y : Point) : Prior y [] := by simp [Prior]

theorem Prior.snoc (h : Prior x w) (hx : Cone 0 x) (hy : Ahead x y) :
    Prior y (w ++ [x]) := by
  refine ⟨?_,?_,List.pairwise_append.mpr ⟨h.2.2,by simp,?_⟩⟩
  · intro u hu
    simp only [List.mem_append,List.mem_singleton] at hu
    rcases hu with hu|rfl
    · exact h.1 _ hu
    exact hx
  · intro u hu
    simp only [List.mem_append,List.mem_singleton] at hu
    rcases hu with hu|rfl
    · exact hy.shift (h.2.1 _ hu).1 (Cone.refl _)
    exact hy
  · simpa only [List.mem_singleton,forall_eq] using h.2.1

def totals (f : Point → ℝ) (x : Point) :=
  {q : ℝ | ∃ w, Prior x w ∧ (w.map f).sum = q}

theorem totals_zero (f : Point → ℝ) (x : Point) : 0 ∈ totals f x :=
  ⟨[],prior_nil x,rfl⟩

theorem totals_le (hf : ∀ x, 0 ≤ f x) (hx : Cone 0 x) {q : ℝ} (hq : q ∈ totals f x) :
    q + f x ≤ bestList 0 x.1.toNat 1 f := by
  obtain ⟨w,h,rfl⟩ := hq
  have ha : (w++[x]).Pairwise Ahead := List.pairwise_append.mpr
    ⟨h.2.2,by simp,by simpa using h.2.1⟩
  have hs : ∀ z ∈ w++[x], Cone 0 z := by
    intro z hz
    rcases List.mem_append.mp hz with h₁|h₁
    · exact h.1 _ h₁
    rwa [List.mem_singleton.mp h₁]
  have he : ∀ z ∈ w++[x], Cone z x := by
    intro z hz
    rcases List.mem_append.mp hz with h₁|h₁
    · exact (h.2.1 _ h₁).1
    rw [List.mem_singleton.mp h₁]
    exact Cone.refl _
  simpa using (valid_of_ahead ha hs he hx.time).le_bestList hf

theorem totals_bounded (hf : ∀ x, 0 ≤ f x) (hx : Cone 0 x) :
    BddAbove (totals f x) :=
  ⟨_,fun _ hq => (le_add_of_nonneg_right (hf _)).trans (totals_le hf hx hq)⟩

def cumulative (f : Point → ℝ) (x : Point) := 2*sSup (totals f x)+f x

theorem cumulative_nonneg (hf : ∀ x, 0 ≤ f x) (hx : Cone 0 x) :
    0 ≤ cumulative f x :=
  add_nonneg (mul_nonneg (by norm_num) (le_csSup (totals_bounded hf hx) (totals_zero f x))) (hf _)

theorem cumulative_le (hf : ∀ x, 0 ≤ f x) (hx : Cone 0 x) :
    cumulative f x ≤ 2*bestList 0 x.1.toNat 1 f := by
  have h : sSup (totals f x) ≤ bestList 0 x.1.toNat 1 f - f x :=
    csSup_le ⟨_,totals_zero _ _⟩ fun _ hq => le_sub_iff_add_le.mpr (totals_le hf hx hq)
  unfold cumulative
  linarith only [h,hf x]

theorem cumulative_step (hf : ∀ x, 0 ≤ f x) (hx : Cone 0 x) (hy : Ahead x y) :
    f x + f y ≤ cumulative f y - cumulative f x := by
  have h : sSup (totals f x) ≤ sSup (totals f y) - f x := by
    apply csSup_le ⟨_,totals_zero _ _⟩
    rintro q ⟨w,hw,rfl⟩
    apply le_sub_iff_add_le.mpr
    exact le_csSup (totals_bounded hf (hx.trans hy.1))
      ⟨_,hw.snoc hx hy,by simp⟩
  unfold cumulative
  linarith only [h]

theorem cumulative_mono (hf : ∀ x, 0 ≤ f x) (hx : Cone 0 x) (hy : Cone x y) :
    cumulative f x ≤ cumulative f y := by
  rcases hy.time.eq_or_lt with he|ht
  · have h := abs_le.mp hy
    rw [show x = y by ext <;> omega]
  exact sub_nonneg.mp ((add_nonneg (hf _) (hf _)).trans (cumulative_step hf hx ⟨hy,ht⟩))

end
end KPZ.Narrow
