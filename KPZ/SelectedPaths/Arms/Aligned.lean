module

public import KPZ.SelectedPaths.Arms.Bill

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Hull Lower Sharp

noncomputable section

open Panels

def start (g : Grid) : Fin g.rows := ⟨0,g.rows_pos⟩

variable {g : Grid} {c : Setup} {ω : Inputs} {X : ℤ → ℤ}
  {J P h t u v l m H : ℕ} {M : ℕ → Marked} {I : ℕ → ℤ} {k : ℤ}
  {A B : ℝ}

theorem panel_mark (s : Aligned g c X J P h ω M I u v k (start g))
    (z : Phases g) (hl : u ≤ t) (hr : t < v) :
    (panelWall J h z (I t) k).Hit c (I t) k ω (M t).point ∧
    (panelWall J h z (I t) k).tag c (I t) k (M t).point ω = M t := by
  have ht : marker g J h (I t) k := ⟨t,by simpa only [Int.cast_natCast] using s.time hl hr⟩
  rw [panelWall,ite_eq_left ht]
  change (common g (I t) k).Hit c (I t) k ω (M t).point ∧
    (common g (I t) k).tag c (I t) k (M t).point ω = M t
  rw [Wall.common_hit s.grid,Wall.common_tag s.grid]
  exact s.wall_mark hl hr

theorem price (s : Aligned g c X J P h ω M I u v k (start g))
    (z : Phases g) (hl : u ≤ t) (hr : t+1 < v) (hx : steps X) (ha : 0 ≤ A) :
    let q := invoice c J h z (I t) (I (t+1)) k A B ω
    q + B*Panels.bit (change c X ω M t < q) ≤ 3*h*A := by
  obtain ⟨hi,hj⟩ := s.next hl hr
  have hu := s.within hl (by omega : t < v)
  have hv := s.within (by omega : u ≤ t+1) hr
  obtain ⟨hw,he⟩ := panel_mark s z hl (by omega : t < v)
  obtain ⟨hw',he'⟩ := panel_mark s z (by omega : u ≤ t+1) hr
  have hn : 0 ≤ (M t).point.height := by
    have hh : 0 ≤ Panels.layer c (u*h) := by unfold Panels.layer; positivity
    exact (by linarith only [hu.2.1,hh])
  have ht := s.ordered (Nat.lt_succ_self t)
  have hd : Coherent g c X k (M t).point (M (t+1)).point :=
    fun w hw h₁ h₂ => by
      simpa only [start,Int.natCast_zero,add_zero] using
        s.strip w ⟨hw,hu.2.1.trans h₁,h₂.trans hv.2.2⟩
  have hf := invoice_or_loss s.grid hx hu.1 hw hn ha B hi hv.1 hw' ht hd
  rw [he,he'] at hf
  intro q
  by_cases h : change c X ω M t < q
  · rw [Panels.bit,ite_eq_left h,mul_one]
    exact (hf.resolve_left h.not_ge).trans (mul_le_mul_of_nonneg_right hj ha)
  rw [Panels.bit,ite_eq_right h,mul_zero,add_zero]
  exact (invoice_bound _ _ _ _ _ _ _ _ hi.le).trans (mul_le_mul_of_nonneg_right hj ha)

def intervalCost (c : Setup) (J h : ℕ) (z : Phases g) (I : ℕ → ℤ) (k : ℤ) (A B : ℝ) (ω : Inputs)
    (t : ℕ) :=
  invoice c J h z (I t) (I (t+1)) k A B ω

theorem total (s : Aligned g c X J P h ω M I u v k (start g))
    (z : Phases g) (A B : ℝ) (ht : u+t < v) :
    I u ≤ I (u+t) ∧ ∑ j ∈ Finset.range t, intervalCost c J h z I k A B ω (u+j) =
      invoice c J h z (I u) (I (u+t)) k A B ω := by
  induction t with
  | zero => simp [invoice]
  | succ t ih =>
    rw [← Nat.add_assoc] at ht
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have h₃ := (s.next (by omega) ht).1.le
    rw [← Nat.add_assoc]
    refine ⟨h₁.trans h₃,?_⟩
    rw [Finset.sum_range_succ,h₂,intervalCost,← invoice_split _ _ _ _ _ _ _ _ h₁ h₃]

theorem compare (s : Aligned g c X J P h ω M I u (u+m+1) k (start g))
    (z : Phases g)
    (hu : u*h = l*H) (hv : (u+m+1)*h = (l+1)*H) (ha : 0 ≤ A) (B : ℝ) :
    invoice c J h z (left g H (l,k)) (right g H (l,k)) k A B ω - 6*h*A ≤
      ∑ j ∈ Finset.range m, intervalCost c J h z I k A B ω (u+j) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := s.caps hu hv
  obtain ⟨hi,he⟩ := total s z A B (Nat.lt_succ_self (u+m))
  rw [he,invoice_split _ _ _ _ _ _ _ _ h₁ (hi.trans h₂),invoice_split _ _ _ _ _ _ _ _ hi h₂]
  linarith only [invoice_bound c J h z k A B ω h₁,invoice_bound c J h z k A B ω h₂,
    mul_le_mul_of_nonneg_right h₃ ha,mul_le_mul_of_nonneg_right h₄ ha]

end
end KPZ.SelectedPaths.Arms
