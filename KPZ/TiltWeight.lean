module

public import KPZ.TiltChoice
public import KPZ.WordBound

@[expose] public section

namespace KPZ

namespace Tilt
open Real
noncomputable section

def q : ℝ := 7/5
def rate : ℝ := 247/250

theorem q_pos : 0 < q := by norm_num [q]
theorem log_pos : 0 < log q := Real.log_pos (by norm_num [q])
theorem rate_pos : 0 < rate := by norm_num [rate]

def Fits (B : Box) (r : History) (x : ℤ) := window x (depth r x + 3) ⊆ B

variable {B : Box} {r : History} {x y i : ℤ} {a : State}

theorem Fits.local_window (h : Fits B r x) : window x 3 ⊆ B := by
  intro y hy
  exact h (mem_window.mpr ((mem_window.mp hy).trans (by omega)))

theorem Fits.skip (h : Fits B (y :: r) x) (he : y ≠ x) : Fits B r x := by
  simpa [Fits,depth,he] using h

theorem Fits.move (h : Fits B (x :: r) x) (hy : y = x ∨ y = x+1 ∨ y = x-1) :
    Fits B r y := by
  intro z hz
  apply h
  rw [mem_window] at hz ⊢
  rw [depth,ite_eq_left rfl]
  rcases hy with rfl | rfl | rfl <;> omega

open Classical in
def amount (B : Box) (a : State) (r : History) (x : ℤ) : ℝ :=
  if Good a r x ∧ Fits B r x then exp (log q * (optimum r x - (x : ℝ))) else 0

def continued (B : Box) (a : Option State) (r : History) (x : ℤ) : ℝ :=
  match a with
  | none => 0
  | some u => amount B u r x

theorem amount_nonneg (B : Box) (a : State) (r : History) (x : ℤ) :
    0 ≤ amount B a r x := by
  unfold amount
  split <;> positivity

theorem continued_nonneg (B : Box) (a : Option State) (r : History) (x : ℤ) :
    0 ≤ continued B a r x := by
  cases a
  · exact le_rfl
  exact amount_nonneg _ _ _ _

theorem amount_of_good (h : Good a r x) (hf : Fits B r x) :
    amount B a r x = exp (log q * (optimum r x - (x : ℝ))) :=
  ite_eq_left ⟨h,hf⟩

theorem amount_far (p : Bound) (ha : p.valid a) (he : y ≠ x) (ho : y-x ∉ sites) :
    amount B a (y :: r) x ≤ amount B a r x := by
  unfold amount at *
  split
  next h =>
    rw [ite_eq_left ⟨h.1.outside p ha he ho,h.2.skip he⟩,optimum_other r he]
  split <;> positivity

theorem amount_off (p : Bound) (ha : p.valid a) (hi : i ∈ sites) :
    amount B a ((x+i) :: r) x ≤ continued B (off a i) r x := by
  by_cases h : Good a ((x+i) :: r) x ∧ Fits B ((x+i) :: r) x
  · have he : x+i ≠ x := by have := active_ne_zero hi; omega
    obtain ⟨u,hu,hg⟩ := h.1.off p ha hi
    rw [amount_of_good h.1 h.2,hu,continued,amount_of_good hg (h.2.skip he),optimum_other r he]
  rw [amount,ite_eq_right h]
  exact continued_nonneg _ _ _ _

theorem amount_ring :
    amount B a (x :: r) x ≤ q * amount B (stay a) r x +
      q * continued B (step a 1) r (x+1) + q⁻¹ * continued B (step a (-1)) r (x-1) := by
  have hp := q_pos
  have h₀ := mul_nonneg hp.le (amount_nonneg B (stay a) r x)
  have hr := mul_nonneg hp.le (continued_nonneg B (step a 1) r (x+1))
  have hl := mul_nonneg (inv_nonneg.mpr hp.le) (continued_nonneg B (step a (-1)) r (x-1))
  by_cases h : Good a (x :: r) x ∧ Fits B (x :: r) x
  · rw [amount_of_good h.1 h.2]
    rcases h.1.choice with ⟨he,hg⟩|⟨he,u,hu,hg⟩|⟨he,u,hu,hg⟩
    · refine le_trans ?_ ((le_add_of_nonneg_right hr).trans (le_add_of_nonneg_right hl))
      rw [he,amount_of_good hg (h.2.move (Or.inl rfl)),← exp_log hp]
      rw [← exp_add,log_exp,Int.cast_add,Int.cast_one]
      exact le_of_eq (congrArg exp (by ring))
    · refine le_trans ?_ ((le_add_of_nonneg_left h₀).trans (le_add_of_nonneg_right hl))
      rw [he,hu,continued,amount_of_good hg (h.2.move (Or.inr (Or.inl rfl))),← exp_log hp,
        ← exp_add,log_exp,Int.cast_add,Int.cast_one]
      exact le_of_eq (congrArg exp (by ring))
    · refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg h₀ hr))
      rw [he,hu,continued,amount_of_good hg (h.2.move (Or.inr (Or.inr rfl))),← exp_log hp,
        ← exp_neg,← exp_add,log_exp,Int.cast_sub,Int.cast_one]
      exact le_of_eq (congrArg exp (by ring))
  rw [amount,ite_eq_right h]
  exact add_nonneg (add_nonneg h₀ hr) hl

end
end Tilt
end KPZ
