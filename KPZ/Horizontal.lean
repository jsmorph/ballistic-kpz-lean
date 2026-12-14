module

public import KPZ.Targets

@[expose] public section

namespace KPZ

open Filter Topology
noncomputable section

theorem Path.from_between {r : History} {x y : ℤ} {w : List Move}
    (p : Path r x w) (hx : x ≤ y) (hy : y ≤ endpoint x w) :
    ∃ v, Path r y v ∧ endpoint y v = endpoint x w := by
  induction p with
  | nil x =>
    have : x = y := le_antisymm hx hy
    subst y
    exact ⟨[],.nil _,rfl⟩
  | @skip i x r w hn p ih =>
    obtain ⟨v,q,e⟩ := ih hx hy
    obtain ⟨u,hu,d,_⟩ := q.insert (List.sublist_cons_of_sublist i (List.Sublist.refl _))
    exact ⟨u,hu,d.trans e⟩
  | @act x r w a p ih =>
    rcases hx.eq_or_lt with e|h
    · subst y
      exact ⟨_,.act a p,rfl⟩
    have hd : a.dest x ≤ y := by cases a <;> simp [Move.dest] <;> omega
    obtain ⟨v,q,e⟩ := ih hd hy
    exact ⟨v,.skip (ne_of_lt h) q,e⟩

@[ext] theorem Target.ext {P Q : Target} (h : P.hit = Q.hit) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

theorem point_skip (x : ℤ) (k : ℕ) {i : ℤ} (hi : i ≠ 0) :
    (point x k).after [i] = point x k := by
  have he : ((point x k).after [i]).hit = (point x k).hit := by
    funext r
    apply propext
    constructor
    · rintro ⟨w,p,e,s⟩
      cases p with
      | skip _ q => exact ⟨w,q,e,s⟩
      | act => contradiction
    · rintro ⟨w,p,e,s⟩
      exact ⟨w,.skip hi p,e,s⟩
  exact Target.ext he

theorem point_first (x : ℤ) (k : ℕ) (h : x ≠ 0 ∨ 0 < k) :
    mu x k = 1 + (point x k).residual [0] := by
  have hn : ¬(point x k).hit [] := by
    rintro ⟨w,p,e,hk⟩
    cases p
    simp [endpoint,score] at e hk
    simp [← e,hk] at h
  have hr := point_reachable x k
  refine tendsto_nhds_unique hr.cost_limit
    (((hr.residual_limit [0]).const_add 1).congr' ?_)
  filter_upwards [hr.eventually,eventually_ge_atTop ({0} : Box)] with B hB h0
  have hmem : (0 : ℤ) ∈ B := Finset.singleton_subset_iff.mp h0
  have he := hB.sum_drop hn
  rw [Finset.sum_eq_single_of_mem 0 hmem] at he
  · simp only [Target.drop,List.nil_append] at he
    linarith
  · intro i _ hi
    unfold Target.drop
    rw [List.nil_append,← List.append_nil [i],← Target.cost_after,point_skip x k hi,sub_self]

theorem forward_remainder (n : ℕ) : mu n 0 ≤ (point ((n : ℤ)+1) 0).residual [0] := by
  have hr := (point_reachable ((n : ℤ)+1) 0).after [0]
  apply hr.relabel_le (Q := point n 0) (Equiv.addRight (-1))
  rintro r ⟨w,p,e,_⟩
  obtain ⟨v,q,ev⟩ : ∃ v, Path r 1 v ∧ endpoint 1 v = n+1 := by
    cases p with
    | skip hn => exact False.elim (hn rfl)
    | act a p =>
      have ha : a.dest 0 ≤ 1 := by cases a <;> decide
      change endpoint (a.dest 0) _ = _ at e
      obtain ⟨v,q,d⟩ := p.from_between ha (by omega)
      exact ⟨v,q,d.trans e⟩
  have hq := q.shift (-1)
  have hd := endpoint_shift 1 (-1) v
  rw [ev] at hd
  exact ⟨v,by simpa using hq,by simpa using hd,Nat.zero_le _⟩

theorem mu_horizontal (x : ℤ) : mu x 0 = (x.natAbs : ℝ) := by
  have hp (n : ℕ) : (n : ℝ) ≤ mu n 0 := by
    induction n with
    | zero => simpa using mu_nonneg 0 0
    | succ n ih =>
      rw [Nat.cast_succ,Nat.cast_succ,point_first _ _ (Or.inl (by omega))]
      linarith [forward_remainder n]
  apply le_antisymm (by simpa using mu_upper x 0)
  have h := hp x.natAbs
  by_cases hx : 0 ≤ x
  · rwa [show (x.natAbs : ℤ) = x by omega] at h
  · rwa [show (x.natAbs : ℤ) = -x by omega,mu_even] at h

end
end KPZ
