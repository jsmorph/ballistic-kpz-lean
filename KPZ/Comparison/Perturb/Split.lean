module

public import KPZ.Comparison.Perturb.Prepare

@[expose] public section

namespace KPZ.Comparison.Perturb

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape Motion

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}
  {κ : ℝ≥0} {m : ℕ}
  {a' d' : ℝ} {i' o' : ℤ}
  {J : ℝ}

structure Pair (S : Set ℝ) (n h : ℝ≥0) (A a d a' d' : ℝ) (i o i' o' : ℤ) : Prop where
  original : Compact S n A a d i o
  changed : Compact S n A a' d' i' o'
  start : |a'-a| ≤ h
  finish : |d'-d| ≤ h
  left : |(i':ℝ)-i| ≤ spatialWidth h
  right : |(o':ℝ)-o| ≤ spatialWidth h

theorem Pair.symm (h₀ : Pair S n h A a d a' d' i o i' o') :
    Pair S n h A a' d' a d i' o' i o :=
  ⟨h₀.changed,h₀.original,by rw [abs_sub_comm]; exact h₀.start,
    by rw [abs_sub_comm]; exact h₀.finish,by rw [abs_sub_comm]; exact h₀.left,
    by rw [abs_sub_comm]; exact h₀.right⟩

theorem Pair.mono (h₀ : Pair S n h A a d a' d' i o i' o') (hS : S ⊆ V) :
    Pair V n h A a d a' d' i o i' o' where
  original := { h₀.original with toSlab := h₀.original.toSlab.mono hS }
  changed := { h₀.changed with toSlab := h₀.changed.toSlab.mono hS }
  start := h₀.start
  finish := h₀.finish
  left := h₀.left
  right := h₀.right

structure Split (S : Set ℝ) (a d e f : ℝ) (i o j k : ℤ) (ρ : Timeline) : Prop where
  left : Portion S a d a e i o i j 0 ρ
  right : Portion S a d f d i o k o 0 ρ
  middle : reaches false (ρ (e,f)) j k
  price : passage a d i o ρ = passage a e i j ρ + passage e f j k ρ + passage f d k o ρ

theorem split (h : Problem S n A a d i o ρ) (hc : Coherent S ρ)
    (he : e ∈ S) (hf : f ∈ S) (h₁ : a < e) (h₂ : f < d) (h₃ : e < f) :
    ∃ j k, Split S a d e f i o j k ρ := by
  obtain ⟨j,hj,hj',h₄⟩ := hc.split h.start he h.finish h₁.le (h₃.trans h₂).le h.path
  obtain ⟨k,hk,hk',h₅⟩ := hc.split he hf h.finish h₃.le h₂.le hj'
  obtain ⟨hl,h₆⟩ := hc.combine h.start he hf h₁.le h₃.le hj hk
  have h₇ := Route.wait hc h.start h.start le_rfl i
  have h₈ := Route.wait hc h.finish h.finish le_rfl o
  exact ⟨j,k,⟨h.start,he,h₁,h₇,hj,.strict (h₃.trans h₂) hj',
      by linarith only [h₄,(h₇.at_equal rfl).2]⟩,
    ⟨hf,h.finish,h₂,.strict (h₁.trans h₃) hl,hk',h₈,
      by linarith only [h₄,h₅,h₆,(h₈.at_equal rfl).2]⟩,hk,by linarith only [h₄,h₅]⟩

theorem Split.replace (h : Split S a d e f i o j k ρ)
    (hc : Coherent S ρ) (ha : a' ∈ S) (hd : d' ∈ S)
    (h₁ : a' < e) (h₂ : f < d') (h₃ : e < f)
    (hl : reaches false (ρ (a',e)) i' j) (hr : reaches false (ρ (f,d')) k o') :
    passage a' d' i' o' ρ ≤ passage a' e i' j ρ + passage e f j k ρ + passage f d' k o' ρ := by
  obtain ⟨h₀,h₄⟩ := hc.combine ha h.left.right h.right.left h₁.le h₃.le hl h.middle
  exact (hc.combine ha h.right.left hd (h₁.trans h₃).le h₂.le h₀ hr).2.trans
    (add_le_add h₄ le_rfl)

end
end KPZ.Comparison.Perturb
