module

public import KPZ.Targets

@[expose] public section

namespace KPZ

def disp (w : List Move) := endpoint 0 w

theorem endpoint_disp (x : ℤ) (w : List Move) : endpoint x w = x + disp w := by
  simpa [disp,add_comm] using endpoint_shift 0 x w

@[simp] theorem disp_append (u v : List Move) : disp (u ++ v) = disp u + disp v := by
  rw [disp,endpoint_append,endpoint_disp]
  rfl

@[simp] theorem disp_cons (a : Move) (w : List Move) : disp (a :: w) = a.dest 0 + disp w := by
  exact endpoint_disp (a.dest 0) w

@[simp] theorem disp_nil : disp [] = 0 := rfl

theorem Move.unit_step (a : Move) : -1 ≤ a.dest 0 ∧ a.dest 0 ≤ 1 := by
  cases a <;> decide

theorem Move.stay_of_reward {a : Move} (h : a.reward ≠ 0) : a = .stay := by
  cases a <;> simp_all [Move.reward]

theorem score_cut (k : ℕ) (w : List Move) (hk : k ≤ score w) :
    ∃ u v, w = u ++ v ∧ score u = k := by
  induction w generalizing k with
  | nil => exact ⟨[],[],rfl,Nat.eq_zero_of_le_zero hk |>.symm⟩
  | cons a w ih =>
    by_cases h : k = 0
    · exact ⟨[],a::w,rfl,h.symm⟩
    rw [score] at hk
    have ha : a.reward ≤ 1 := by cases a <;> decide
    obtain ⟨u,v,e,s⟩ := ih (k-a.reward) (by omega)
    exact ⟨a::u,v,by rw [e,List.cons_append],by rw [score,s]; omega⟩

def Half (w : List Move) (x : ℤ) (k : ℕ) : Prop :=
  ∃ a b c, w = a ++ b ++ c ∧ disp b = x ∧ k ≤ score b ∧ k ≤ score a + score c

private theorem slide {w : List Move} {x : ℤ} {k : ℕ} (hn : ¬Half w x k)
    (n : ℕ) (a b c d : List Move) (hl : b.length + d.length ≤ n)
    (hw : w = a ++ b ++ c ++ d) (hu : k ≤ score a + score b) (hv : k ≤ score c + score d)
    (hi : k ≤ score b + score c) (ho : k ≤ score a + score d) :
    disp b + disp c ≠ x ∧ (disp b + disp c < x ↔ disp c + disp d < x) := by
  induction n generalizing a b c d
  all_goals
    have hne : disp b + disp c ≠ x := by
      intro he
      exact hn ⟨a,b ++ c,d,by simpa only [List.append_assoc] using hw,by rw [disp_append,he],
        by rw [score_append]; exact hi,ho⟩
    refine ⟨hne,?_⟩
  case zero =>
    have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
    have hd : d = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hb,hd]
  case succ n ih =>
    cases b with
    | nil =>
      cases d with
      | nil => simp
      | cons v d =>
        have hh := v.unit_step
        simp only [List.length_cons,List.length_nil,score,disp_nil,disp_cons] at hl hi hu hv ho hne ⊢
        obtain ⟨he,hs⟩ := ih a [] (c ++ [v]) d (by simp; omega)
          (by simpa [List.append_assoc] using hw)
          (by simp [score]; omega) (by simp [score_append,score]; omega)
          (by simp [score_append,score]; omega) (by omega)
        simp only [disp_append,disp_cons,disp_nil] at he hs
        omega
    | cons u b =>
      have hh := u.unit_step
      by_cases hb : u.reward = 0 ∨ d = []
      · simp only [List.length_cons,score,disp_cons] at hl hi hu hne ⊢
        have h' : k ≤ score b + score c := by
          rcases hb with h|rfl
          · omega
          · simp [score] at hv; omega
        obtain ⟨he,hs⟩ := ih (a ++ [u]) b c d (by omega)
          (by simpa [List.append_assoc] using hw)
          (by simp [score_append,score]; omega) hv h'
          (by simp [score_append,score]; omega)
        omega
      push Not at hb
      obtain ⟨hu',hd⟩ := hb
      have eu := Move.stay_of_reward hu'
      subst u
      cases d with
      | nil => contradiction
      | cons v d =>
        have hg := v.unit_step
        have h0 : Move.dest 0 .stay = 0 := rfl
        have h1 : Move.stay.reward = 1 := rfl
        simp only [List.length_cons,score,disp_cons,h0,h1] at hl hi hu hv ho hne ⊢
        by_cases h : v.reward = 0
        · obtain ⟨he,hs⟩ := ih a (.stay :: b) (c ++ [v]) d (by simp; omega)
            (by simpa [List.append_assoc] using hw)
            (by simp [score,Move.reward]; omega) (by simp [score_append,score]; omega)
            (by simp [score_append,score,h1]; omega) (by omega)
          simp only [disp_append,disp_cons,disp_nil,h0] at he hs
          omega
        · have ev := Move.stay_of_reward h
          subst v
          simp only [h0,h1] at hv ho ⊢
          obtain ⟨he,hs⟩ := ih (a ++ [.stay]) b (c ++ [.stay]) d (by omega)
            (by simpa [List.append_assoc] using hw)
            (by simp [score_append,score,Move.reward]; omega)
            (by simp [score_append,score,Move.reward]; omega)
            (by simp [score_append,score,Move.reward]; omega)
            (by simp [score_append,score,Move.reward]; omega)
          simp only [disp_append,disp_cons,disp_nil,h0] at he hs
          omega

theorem half_exists {w : List Move} {x : ℤ} {k : ℕ}
    (hx : disp w = 2*x) (hk : 2*k ≤ score w) : Half w x k := by
  by_contra hn
  obtain ⟨u,v,rfl,e⟩ := score_cut k w (by omega)
  rw [score_append] at hk
  rw [disp_append] at hx
  have h := slide hn (u.length + v.length) [] u [] v le_rfl (by simp)
    (by simp [score,e]) (by simp [score]; omega) (by simp [score,e]) (by simp [score]; omega)
  simp only [disp_nil] at h
  omega

theorem Path.split_moves {r : History} {x : ℤ} {u v : List Move} (p : Path r x (u ++ v)) :
    ∃ a b, r = a ++ b ∧ Path a x u ∧ Path b (endpoint x u) v := by
  induction r generalizing u x with
  | nil =>
    cases u with
    | nil => exact ⟨[],[],rfl,.nil _,p⟩
    | cons a u => cases p
  | cons i r ih =>
    cases u with
    | nil => exact ⟨[],_,rfl,.nil _,p⟩
    | cons m u =>
      rw [List.cons_append] at p
      cases p with
      | skip hn q =>
        obtain ⟨a,b,e,p₁,p₂⟩ := ih (u := m::u) q
        exact ⟨i::a,b,by rw [e,List.cons_append],.skip hn p₁,p₂⟩
      | act _ q =>
        obtain ⟨a,b,e,p₁,p₂⟩ := ih q
        exact ⟨i::a,b,by rw [e,List.cons_append],.act m p₁,p₂⟩

theorem Path.half {r : History} {w : List Move} {x : ℤ} {k : ℕ} (p : Path r 0 w)
    (hx : disp w = 2*x) (hk : 2*k ≤ score w) :
    ∃ a b c u v z, r = a ++ b ++ c ∧ w = u ++ v ++ z ∧
      Path a 0 u ∧ Path b (disp u) v ∧ Path c (disp u + disp v) z ∧
      disp v = x ∧ disp u + disp z = x ∧ k ≤ score v ∧ k ≤ score u + score z := by
  obtain ⟨u,v,z,rfl,hv,sv,s⟩ := half_exists hx hk
  obtain ⟨ab,c,e,pab,pc⟩ := p.split_moves
  obtain ⟨a,b,rfl,pa,pb⟩ := pab.split_moves
  rw [disp_append,disp_append] at hx
  change Path c (disp (u ++ v)) z at pc
  rw [disp_append] at pc
  exact ⟨a,b,c,u,v,z,e,rfl,pa,pb,pc,hv,by omega,sv,s⟩

end KPZ
