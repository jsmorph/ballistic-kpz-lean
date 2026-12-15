module

public import KPZ.Comparison.Shape.Decay

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}
  {N l m : ℕ} {n : ℝ≥0} {a d e u : ℝ}
  {S : Set ℝ} {f g : ℝ} {o : ℤ}

theorem next_grid (l : ℕ) (j : ℤ) : atGrid l (j+1) = atGrid l j + tick l := by
  simp [atGrid,add_mul]

theorem before_next (l : ℕ) (j : ℤ) : atGrid l j < atGrid l (j+1) := by
  rw [next_grid]
  exact lt_add_of_pos_right _ (NNReal.coe_pos.mpr (tick_pos _))

theorem finer (l : ℕ) (j : ℤ) : atGrid (l+1) j = atGrid l (2*j) := by
  simp only [atGrid,tick_real,Int.cast_mul,Int.cast_ofNat,pow_succ]
  ring

theorem OnGrid.full_wait (h : OnGrid q ε M C p n r ρ) (hq : Cone q) (hM : 1 ≤ M)
    (hl : tick l ≤ n) (hj : |atGrid l j| ≤ 2*n) (i : ℤ) :
    passage (atGrid l j) (atGrid l (j+1)) i i ρ ≤ C*errorScale n (tick l) i r p := by
  have he := (h l j 1 hl hj le_rfl (by simpa) i).2 i
  have hd : gridWidth l 1 = tick l := by simp [gridWidth]
  rw [hd] at he
  have hp := hq.pos
  have ht := NNReal.coe_pos.mpr (tick_pos l)
  have hh := he.upper (by rw [sub_self,abs_zero]; positivity)
  rw [sub_self,hq.bill_zero,mul_zero,zero_add,mul_assoc] at hh
  rw [passage,grid_duration (by decide : (1:ℤ) ≤ 1),hd]
  exact hh

def Wait (S : Set ℝ) (ρ : Timeline) (i : ℤ) (a d E : ℝ) :=
  ∀ u ∈ S, a ≤ u → u ≤ d → passage a u i i ρ ≤ E ∧ passage u d i i ρ ≤ E

theorem Wait.mono (h : Wait S ρ i a d E) (hh : E ≤ H) : Wait S ρ i a d H := by
  intro u hu h₁ h₂
  obtain ⟨hl,hr⟩ := h u hu h₁ h₂
  exact ⟨hl.trans hh,hr.trans hh⟩

theorem Coherent.halves (h : Coherent S ρ) (ha : a ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (h₁ : a ≤ d) (h₂ : d ≤ e) (hl : Wait S ρ i a d E) (hr : Wait S ρ i d e E)
    (ha' : passage a d i i ρ ≤ H) (hd' : passage d e i i ρ ≤ H) (hh : 0 ≤ H) :
    Wait S ρ i a e (E+H) := by
  intro u hu h₃ h₄
  rcases le_total u d with h₅ | h₅
  · obtain ⟨hf,hg⟩ := hl u hu h₃ h₅
    exact ⟨hf.trans (le_add_of_nonneg_right hh),
      (h.vertical hu hd he h₅ h₂ i).trans (add_le_add hg hd')⟩
  obtain ⟨hf,hg⟩ := hr u hu h₅ h₄
  exact ⟨(h.vertical ha hd hu h₁ h₅ i).trans ((add_le_add ha' hf).trans_eq (add_comm _ _)),
    hg.trans (le_add_of_nonneg_right hh)⟩

theorem OnGrid.wait_sum (h : OnGrid q ε M C p n r ρ) (hq : Cone q) (hM : 1 ≤ M)
    (hC : 0 ≤ C) (hp : 0 ≤ p) (hr : 1 ≤ r) (hc : Coherent (withGrid S) ρ)
    (hl : tick l ≤ n) (hj : -(2*n:ℝ) ≤ atGrid l j) (hj' : atGrid l (j+1) ≤ 2*n) (i : ℤ) :
    Wait (withGrid S) ρ i (atGrid l j) (atGrid l (j+1))
      (speed+C*∑ k ∈ Finset.range l, errorScale n (tick k) i r p) := by
  induction l generalizing j with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,mul_zero,add_zero]
    intro u _ h₁ h₂
    have ht : atGrid 0 (j+1) = atGrid 0 j + 1 := by simp [next_grid,tick]
    have hh (a d : ℝ) (ha : a ≤ d) (hd : d-a ≤ 1) :
        passage a d i i ρ ≤ speed :=
      (passage_le ha i i ρ).trans (mul_le_of_le_one_right speed_pos.le hd)
    exact ⟨hh _ _ h₁ (by linarith),hh _ _ h₂ (by linarith)⟩
  | succ l ih =>
    rw [finer] at hj
    rw [finer,show 2*(j+1) = 2*j+1+1 by ring] at hj'
    rw [finer,finer,show 2*(j+1) = 2*j+1+1 by ring,Finset.sum_range_succ,mul_add,← add_assoc]
    have hv := (tick_mono.monotone (Nat.le_succ l)).trans hl
    have ha := (before_next l (2*j)).le
    have hb := (before_next l (2*j+1)).le
    have he := error_one ((tick_pos _).trans_le hl) hr hp (tick l) i
    exact hc.halves (mem_grid _ _) (mem_grid _ _) (mem_grid _ _) ha hb
      (ih hv hj (hb.trans hj')) (ih hv (hj.trans ha) hj')
      (h.full_wait hq hM hv (abs_le.mpr ⟨hj,ha.trans (hb.trans hj')⟩) i)
      (h.full_wait hq hM hv (abs_le.mpr ⟨hj.trans ha,hb.trans hj'⟩) i)
      (mul_nonneg hC (zero_le_one.trans he))

theorem waits (hg : BetaGrowth) (hq : Cone q) (hM : 1 ≤ M) (hC : 0 < C) (hp : 0 < p) :
    ∃ D : ℝ, 0 < D ∧ ∀ {S : Set ℝ} {n : ℝ≥0} {r : ℝ} {ρ : Timeline} {l : ℕ} {j : ℤ},
      1 ≤ r → Coherent (withGrid S) ρ → OnGrid q ε M C p n r ρ →
      tick l ≤ n → -(2*n:ℝ) ≤ atGrid l j → atGrid l (j+1) ≤ 2*n → ∀ i : ℤ,
      Wait (withGrid S) ρ i (atGrid l j) (atGrid l (j+1)) (D*errorScale n (tick l) i r p) := by
  obtain ⟨D,hD,h⟩ := error_dyadic hg hp
  have hs := speed_pos
  refine ⟨speed+C*D,by positivity,?_⟩
  intro S n r ρ l j hr hc he hl hj hj' i
  apply (he.wait_sum hq hM hC.le hp.le hr hc hl hj hj' i).mono
  have hn := (tick_pos l).trans_le hl
  rw [add_mul,mul_assoc]
  exact add_le_add (le_mul_of_one_le_right hs.le (error_one hn hr hp.le _ _))
    (mul_le_mul_of_nonneg_left (h n hn i r hr l) hC.le)

end
end KPZ.Comparison.Shape
