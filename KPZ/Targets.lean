module

public import KPZ.PassageComparison
public import KPZ.Mean

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def point (x : ℤ) (k : ℕ) : Target where
  hit r := ∃ w, Path r 0 w ∧ endpoint 0 w = x ∧ k ≤ score w
  mono := by
    rintro r s h ⟨w,p,e,hk⟩
    obtain ⟨q,pq,eq,sq,_⟩ := p.insert h
    exact ⟨q,pq,eq.trans e,hk.trans sq⟩

def free (k : ℕ) : Target where
  hit r := k ≤ best r 0
  mono := fun h hk => hk.trans (best_mono h _)

def mu (x : ℤ) (k : ℕ) := (point x k).meanTime

def freeMean (k : ℕ) := (free k).meanTime

theorem endpoint_append (x : ℤ) (u v : List Move) :
    endpoint x (u ++ v) = endpoint (endpoint x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (a.dest x)

theorem endpoint_shift (x y : ℤ) (w : List Move) :
    endpoint (x + y) w = endpoint x w + y := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have h : a.dest (x+y) = a.dest x + y := by cases a <;> simp [Move.dest] <;> omega
    rw [endpoint,h,ih,endpoint]

theorem Path.shift {r : History} {x : ℤ} {w : List Move} (p : Path r x w) (y : ℤ) :
    Path (r.map (Equiv.addRight y)) (x+y) w := by
  induction p with
  | nil => exact .nil _
  | skip hn _ ih => exact .skip ((Equiv.addRight y).injective.ne hn) ih
  | @act x r w a p ih =>
    have h : a.dest (x+y) = a.dest x + y := by cases a <;> simp [Move.dest] <;> omega
    exact .act a (h.symm ▸ ih)

def Move.flip : Move → Move
  | .stay => .stay
  | .left => .right
  | .right => .left

theorem score_flip (w : List Move) : score (w.map Move.flip) = score w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [score,Move.flip,ih,Move.reward]

theorem endpoint_flip (x : ℤ) (w : List Move) :
    endpoint (-x) (w.map Move.flip) = -endpoint x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have h : a.flip.dest (-x) = -a.dest x := by cases a <;> simp [Move.flip,Move.dest] <;> omega
    rw [List.map_cons,endpoint,h,ih,endpoint]

theorem Path.flip {r : History} {x : ℤ} {w : List Move} (p : Path r x w) :
    Path (r.map (Equiv.neg ℤ)) (-x) (w.map Move.flip) := by
  induction p with
  | nil => exact .nil _
  | skip hn _ ih => exact .skip ((Equiv.neg ℤ).injective.ne hn) ih
  | @act x r w a p ih =>
    have h : a.flip.dest (-x) = -a.dest x := by cases a <;> simp [Move.flip,Move.dest] <;> omega
    exact .act a.flip (h.symm ▸ ih)

theorem point_flip (x : ℤ) (k : ℕ) (r : History) :
    (point x k).hit r → (point (-x) k).hit (r.map (Equiv.neg ℤ)) := by
  rintro ⟨w,p,e,hk⟩
  exact ⟨w.map Move.flip,by simpa using p.flip,by simpa [e] using endpoint_flip 0 w,
    by simpa [score_flip]⟩

theorem path_exists (x : ℤ) (w : List Move) : ∃ r, Path r x w ∧ r.length = w.length := by
  induction w generalizing x with
  | nil => exact ⟨[],.nil _,rfl⟩
  | cons a w ih =>
    obtain ⟨r,p,hr⟩ := ih (a.dest x)
    exact ⟨x :: r,.act a p,by simp [hr]⟩

theorem straight_word (x : ℤ) (k : ℕ) :
    ∃ w, endpoint 0 w = x ∧ score w = k ∧ w.length = x.natAbs + k := by
  have h (n : ℕ) :
      ∃ w, endpoint 0 w = n ∧ score w = k ∧ w.length = n+k := by
    induction n with
    | zero =>
      induction k with
      | zero => exact ⟨[],rfl,rfl,rfl⟩
      | succ k ih =>
        obtain ⟨w,e,s,l⟩ := ih
        exact ⟨.stay::w,e,by simp [score,s,Move.reward,Nat.add_comm],by simp [l]⟩
    | succ n ih =>
      obtain ⟨w,e,s,l⟩ := ih
      exact ⟨.right::w,by rw [endpoint,Move.dest,endpoint_shift,e]; omega,
        by simp [score,s,Move.reward],by simp [l]; omega⟩
  obtain ⟨w,e,s,l⟩ := h x.natAbs
  by_cases hx : 0 ≤ x
  · exact ⟨w,by omega,s,l⟩
  · have he := endpoint_flip 0 w
    rw [neg_zero,e] at he
    exact ⟨w.map Move.flip,by omega,by rw [score_flip,s],by rw [List.length_map,l]⟩

theorem point_word (x : ℤ) (k : ℕ) :
    ∃ r, (point x k).hit r ∧ r.length = x.natAbs + k := by
  obtain ⟨w,e,s,l⟩ := straight_word x k
  obtain ⟨r,p,h⟩ := path_exists 0 w
  exact ⟨r,⟨w,p,e,s.ge⟩,h.trans l⟩

theorem point_reachable (x : ℤ) (k : ℕ) : (point x k).Reachable := by
  obtain ⟨r,h,_⟩ := point_word x k
  exact Target.reachable_of_word h

theorem free_reachable (k : ℕ) : (free k).Reachable :=
  Target.reachable_of_word (w := List.replicate k 0) (best_replicate 0 k).ge

theorem mu_nonneg (x : ℤ) (k : ℕ) : 0 ≤ mu x k := (point x k).meanTime_nonneg

theorem mu_upper (x : ℤ) (k : ℕ) : mu x k ≤ (x.natAbs : ℝ) + k := by
  obtain ⟨r,h,e⟩ := point_word x k
  simpa [mu,e] using Target.meanTime_le_of_word h

theorem freeMean_upper (k : ℕ) : freeMean k ≤ k := by
  simpa [freeMean] using Target.meanTime_le_of_word
    (show (free k).hit (List.replicate k 0) from (best_replicate 0 k).ge)

theorem mu_even (x : ℤ) (k : ℕ) : mu (-x) k = mu x k := by
  have h (y : ℤ) := (point_reachable y k).relabel_le (Equiv.neg ℤ) (point_flip y k)
  exact le_antisymm (h x) (by simpa [mu] using h (-x))

theorem mu_subadd (x y : ℤ) (k l : ℕ) : mu (x+y) (k+l) ≤ mu x k + mu y l := by
  apply (point_reachable x k).subadd (point_reachable y l) (R := point (x+y) (k+l))
  rintro r ⟨u,p,e,hu⟩
  refine ⟨Equiv.addRight x,?_⟩
  rintro s ⟨w,q,d,hw⟩
  have hq := q.shift x
  rw [zero_add] at hq
  refine ⟨u ++ w,p.append (by rw [e]; exact hq),?_,by rw [score_append]; exact Nat.add_le_add hu hw⟩
  rw [endpoint_append,e,← zero_add x,endpoint_shift,d]
  omega

theorem freeMean_subadd (k l : ℕ) : freeMean (k+l) ≤ freeMean k + freeMean l := by
  apply (free_reachable k).subadd (free_reachable l) (R := free (k+l))
  intro r hr
  obtain ⟨u,p,e⟩ := best_attained r 0
  refine ⟨Equiv.addRight (endpoint 0 u),?_⟩
  intro s hs
  obtain ⟨w,q,d⟩ := best_attained s 0
  have hq := q.shift (endpoint 0 u)
  rw [zero_add] at hq
  apply le_trans _ (p.append hq).le_best
  rw [score_append,← e,← d]
  exact Nat.add_le_add hr hs

theorem freeMean_le_mu (x : ℤ) (k : ℕ) : freeMean k ≤ mu x k := by
  apply Target.meanTime_mono (Q := free k) (point_reachable x k)
  rintro r ⟨w,p,_,hr⟩
  exact hr.trans p.le_best

theorem mu_mono (x : ℤ) : Monotone (mu x) := by
  intro k l h
  apply Target.meanTime_mono (Q := point x k) (point_reachable x l)
  rintro r ⟨w,p,e,hr⟩
  exact ⟨w,p,e,h.trans hr⟩

theorem mu_lipschitz (x y : ℤ) (k l : ℕ) :
    |mu x k - mu y l| ≤ ((x-y).natAbs : ℝ) + |(k : ℝ) - l| := by
  have h (a b : ℤ) (m n : ℕ) :
      mu a m - mu b n ≤ ((a-b).natAbs : ℝ) + |(m : ℝ) - n| := by
    have hu := mu_subadd (a-b) b (m-n) n
    rw [sub_add_cancel] at hu
    have hm := mu_mono a (show m ≤ m-n+n by omega)
    have ht : ((m-n : ℕ) : ℝ) ≤ |(m : ℝ) - n| := by
      rcases le_total n m with h|h
      · rw [Nat.cast_sub h]
        exact le_abs_self _
      · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
        exact abs_nonneg _
    linarith [mu_upper (a-b) (m-n)]
  apply abs_sub_le_iff.mpr
  exact ⟨h _ _ _ _,by simpa only [show (y-x).natAbs = (x-y).natAbs by omega,abs_sub_comm (l : ℝ) k] using h y x l k⟩

theorem free_arrived {ω : Slice} (h : FiniteDepth ω 0) (k : ℕ) :
    (free k).arrived ω ↔ k ≤ seed 0 ω := by
  constructor
  · rintro ⟨B,hB⟩
    exact le_trans hB (h.le_seed B)
  · intro hk
    obtain ⟨B,w,p,e⟩ := h.attained
    exact ⟨B,hk.trans (e.ge.trans p.le_best)⟩

theorem free_event (t : ℝ≥0) (k : ℕ) :
    {ω | (free k).arrived ω} =ᵐ[clocks t] {ω | k ≤ seed 0 ω} := by
  filter_upwards [finite_depth t] with ω h
  exact free_arrived (h 0) k

end
end KPZ
