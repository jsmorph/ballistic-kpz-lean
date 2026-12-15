module

public import KPZ.Avoidance.Gap
public import KPZ.Comparison.Motion.Portion

@[expose] public section

namespace KPZ.Avoidance

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Comparison.Shape Intervals Comparison.Endpoint Comparison.Motion

variable {S : Set ℝ} {t m a d e f L q b v s c : ℝ} {ρ : Timeline}
  {i j k x y : ℤ}

structure Grid (S : Set ℝ) (t : ℝ) : Prop where
  zero : 0 ∈ S
  last : t ∈ S
  nat : ∀ k : ℕ, (k:ℝ) ∈ S

theorem Grid.enlarge (hg : Grid S t) (he : 0 ≤ e) (hf : f ≤ t)
    (hL : 1 ≤ L) (hL' : L ≤ t) (hl : f-e ≤ L) :
    ∃ a ∈ S, ∃ d ∈ S, 0 ≤ a ∧ a ≤ e ∧ f ≤ d ∧ d ≤ t ∧ L ≤ d-a ∧ d-a ≤ 3*L := by
  let a := ⌊min e (t-L)⌋₊
  let d := ⌈max f (a+L)⌉₊
  have ha : (a:ℝ) ≤ min e (t-L) := Nat.floor_le (le_min he (sub_nonneg.mpr hL'))
  have ha' : min e (t-L) < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have hf' : f ≤ (a:ℝ)+L+1 := by rcases min_choice e (t-L) with h|h <;> rw [h] at ha' <;> linarith
  obtain ⟨hd,hd'⟩ := max_le_iff.mp (show max f (a+L) ≤ (d:ℝ) from Nat.le_ceil _)
  have hd'' : (d:ℝ) < max f (a+L) + 1 :=
    Nat.ceil_lt_add_one (le_max_of_le_right (by have := Nat.cast_nonneg (α:=ℝ) a; linarith))
  have hd₀ := max_le hf' (le_add_of_nonneg_right zero_le_one : a+L ≤ (a:ℝ)+L+1)
  refine ⟨a,hg.nat _,min d t,?_,Nat.cast_nonneg _,(le_min_iff.mp ha).1,
    le_min hd hf,min_le_right _ _,le_sub_iff_add_le'.mpr ?_,?_⟩
  · rcases min_choice (d:ℝ) t with h|h <;> rw [h]
    · exact hg.nat _
    exact hg.last
  · exact le_min hd' (by linarith [(le_min_iff.mp ha).2])
  linarith only [min_le_left (d:ℝ) t,hd'',hd₀,hL]

theorem enclose (hg : Grid S t) (hc : Coherent S ρ)
    (h : Portion S 0 t e f 0 i j k 0 ρ)
    (ha : a ∈ S) (hd : d ∈ S) (ha₁ : 0 ≤ a) (ha₂ : a ≤ e)
    (hd₁ : f ≤ d) (hd₂ : d ≤ t) :
    ∃ x y, Portion S 0 t a d 0 i x y 0 ρ ∧ Portion S a d e f x y j k 0 ρ := by
  obtain ⟨x,hx,hx',he⟩ := h.before.split hc hg.zero ha h.left ha₁ ha₂
  obtain ⟨y,hy,hy',hf⟩ := h.after.split hc h.right hd hg.last hd₁ hd₂
  obtain ⟨h₁,h₂⟩ := hx'.append (.strict h.time h.path) hc ha h.left h.right
  obtain ⟨h₃,h₄⟩ := h₁.append hy hc ha h.right hd
  have hp : Portion S 0 t a d 0 i x y 0 ρ :=
    ⟨ha,hd,(ha₂.trans_lt h.time).trans_le hd₁,hx,h₃.path,hy',
      by linarith only [h.bound,he,hf,h₂,h₄]⟩
  exact ⟨x,y,hp,h.left,h.right,h.time,hx',h.path,hy,
    by linarith only [h.bound,he,hf,hp.total hc hg.zero hg.last]⟩

end
end KPZ.Avoidance
