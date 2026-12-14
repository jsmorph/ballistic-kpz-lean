module

public import KPZ.Witness.Marks

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

def units (d : ℕ) : ℕ → List History → List History
  | 0, _ => []
  | n+1, rs => (rs.take d).flatten :: units d n (rs.drop d)

@[simp] theorem units_length (d n : ℕ) (rs : List History) : (units d n rs).length = n := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih => simp [units,ih]

theorem units_add (d m n : ℕ) (rs : List History) :
    units d (m+n) rs = units d m rs ++ units d n (rs.drop (m*d)) := by
  induction m generalizing rs with
  | zero => simp [units]
  | succ m ih =>
    rw [Nat.succ_add,units,units,ih,List.cons_append,List.drop_drop,Nat.succ_mul,
      add_comm d (m*d)]

theorem units_take (d n : ℕ) (rs : List History) :
    units d n (rs.take (n*d)) = units d n rs := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    rw [units,units,Nat.succ_mul,List.take_take,min_eq_left (by omega),List.drop_take,
      Nat.add_sub_cancel,ih]

theorem trace_segment {m n : ℕ} (B : ℕ → Box) {u w v : List History}
    (hm : m ≤ u.length) (hn : u.length + w.length ≤ m+n) :
    (trace B u.length w).Sublist (trace B m (((u++w++v).drop m).take n)) := by
  have hl : (u.drop m).length + w.length ≤ n := by rw [List.length_drop]; omega
  rw [List.append_assoc,List.drop_append_of_le_length hm,List.take_append,
    List.take_of_length_le (by omega),List.take_append,List.take_of_length_le (by omega),
    trace_append,List.length_drop,Nat.add_sub_of_le hm,trace_append]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

theorem trace_constant (B : ℕ → Box) (C : Box) (a : ℕ) (rs : List History)
    (h : ∀ j < rs.length, B (a+j) = C) : trace B a rs = restrict C rs.flatten := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    have ha := h 0 (by simp)
    have hb (j : ℕ) (hj : j < rs.length) : B (a+1+j) = C := by
      rw [show a+1+j = a+(j+1) by omega]
      exact h _ (by simpa)
    simp only [Nat.add_zero] at ha
    simp [trace,ha,ih _ hb,restrict]

def tickBand (d : ℕ) (c b R : ℝ) (k : ℕ) := band (c+b*(k/d : ℕ)) R

theorem tube_units {d : ℕ} (hd : 0 < d) (c b R : ℝ) (a n : ℕ) (rs : List History) :
    tube (c+b*a) b R (units d n rs) =
      trace (tickBand d c b R) (a*d) (rs.take (n*d)) := by
  induction n generalizing a rs with
  | zero => simp [units,trace]
  | succ n ih =>
    have hb (j : ℕ) (hj : j < (rs.take d).length) :
        tickBand d c b R (a*d+j) = band (c+b*a) R := by
      rw [List.length_take] at hj
      rw [tickBand,add_comm (a*d),Nat.add_mul_div_right j a hd,
        Nat.div_eq_of_lt (by omega),zero_add]
    rw [units,tube_cons,Nat.succ_mul,add_comm (n*d),List.take_add,trace_append,
      trace_constant _ _ _ _ hb,show c+b*a+b = c+b*((a+1 : ℕ) : ℝ) by push_cast; ring,ih]
    by_cases hl : d ≤ rs.length
    · rw [List.length_take,min_eq_left hl,Nat.succ_mul]
    · rw [List.drop_eq_nil_of_le (le_of_not_ge hl)]
      simp [trace]

end
end KPZ.Witness
