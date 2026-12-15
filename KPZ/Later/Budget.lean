module

public import KPZ.Later.Path

@[expose] public section

namespace KPZ.Later

open MeasureTheory Set Filter Penalty Road Local Junction
open scoped Classical
noncomputable section

variable {d c : Setup} {i j k t : ℤ} {ω : Inputs} {n m : ℕ}

theorem budget_add (r : Route) (Λ : ℕ) (t : ℤ) (m n : ℕ) :
    r.budget Λ t (m+n) = r.budget Λ t m + r.budget Λ (t+m) n := by
  unfold Route.budget
  rw [← integral_add (r.defect_regular _ _ _).2 (r.defect_regular _ _ _).2]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [Route.defect,Route.charge,travel_add,Nat.cast_add,← add_assoc]
  ring

theorem budget_mono (r : Route) (d : Setup) (t : ℤ) (h : m ≤ n) :
    r.budget d.Λ t m ≤ r.budget d.Λ t n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [budget_add]
  exact le_add_of_nonneg_right (r.budget_nonneg d.valid _ _)

theorem budget_eq {r s : Route} (Λ : ℕ)
    (he : ∀ ω i, t ≤ i → i ≤ t+n → r.site ω i = s.site ω i) :
    r.budget Λ t n = s.budget Λ t n := by
  apply integral_congr_ae
  filter_upwards with ω
  have h : r.charge Λ t n ω = s.charge Λ t n ω := by
    unfold Route.charge travel
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [he ω (t+i) (by omega) (by omega),he ω (t+i+1) (by omega) (by omega)]
  simp only [Route.defect,h,Route.mark,he ω t le_rfl (by omega),he ω (t+n) (by omega) le_rfl]

def length (d : Setup) (n : ℕ) := 4*n*d.f.layers

theorem end_time (d : Setup) (j : ℤ) (n : ℕ) :
    cut d j + length d n = cut d (j+n) := by
  unfold cut length
  push_cast
  ring

theorem piece_budget (d : Setup) (j : ℤ) :
    (path d).budget d.Λ (cut d j) (length d 1) ≤ 8*d.β := by
  have h : ∀ ω i, cut d j ≤ i → i ≤ cut d j + length d 1 →
      (path d).site ω i = (arc d j (j+1)).site ω i := by
    intro ω i hi hi'
    rw [end_time,Nat.cast_one] at hi'
    exact position_eq hi hi' ω
  rw [budget_eq _ h]
  simpa only [length,mul_one,Nat.cast_ofNat,show (2:ℝ)*4 = 8 by norm_num]
    using arc_budget d j (j+1) (cut d j) 4

theorem path_budget (d : Setup) (j : ℤ) (n : ℕ) :
    (path d).budget d.Λ (cut d j) (length d n) ≤ 8*n*d.β := by
  induction n with
  | zero => simp [Route.budget,length,Route.defect,Route.charge]
  | succ n ih =>
    rw [show length d (n+1) = length d n + length d 1 by unfold length; ring,
      budget_add,end_time,Nat.cast_succ]
    exact (add_le_add ih (piece_budget d (j+n))).trans_eq (by ring)

theorem partial_budget (d : Setup) (n : ℕ) :
    (path d).budget d.Λ 0 n ≤ (2*n/d.f.layers+8)*d.β := by
  let m := n/(4*d.f.layers)
  have h := d.layers
  have hp : 0 < 4*d.f.layers := by positivity
  have hu : n ≤ length d (m+1) := by
    rw [length,mul_right_comm]
    exact (Nat.lt_mul_div_succ n hp).le
  have hl : 4*d.f.layers*m ≤ n := Nat.mul_div_le _ _
  have hl' : 4*(d.f.layers:ℝ)*m ≤ n := by exact_mod_cast hl
  have ha := path_budget d 0 (m+1)
  rw [show cut d 0 = 0 by simp [cut],Nat.cast_succ] at ha
  refine ((budget_mono _ d 0 hu).trans ha).trans (mul_le_mul_of_nonneg_right ?_ d.positive.le)
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith only [hl']

end
end KPZ.Later
