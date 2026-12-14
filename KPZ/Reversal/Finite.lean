module

public import KPZ.Strip

@[expose] public section

namespace KPZ.Reversal

/-- Entry `(x,y,k)` asserts a score of at least `k` from `x` to `y`. -/
abbrev Matrix := ℤ → ℤ → ℕ → Prop

def mul (A B : Matrix) (x y : ℤ) (k : ℕ) :=
  ∃ z a b, A x z a ∧ B z y b ∧ k ≤ a+b

def tr (A : Matrix) (x y : ℤ) (k : ℕ) := A y x k

theorem assoc (A B C : Matrix) : mul (mul A B) C = mul A (mul B C) := by
  funext x y k
  apply propext
  constructor
  · rintro ⟨z,d,c,⟨w,a,b,ha,hb,hd⟩,hc,hk⟩
    exact ⟨w,a,b+c,ha,⟨z,b,c,hb,hc,le_rfl⟩,by omega⟩
  · rintro ⟨w,a,d,ha,⟨z,b,c,hb,hc,hd⟩,hk⟩
    exact ⟨z,a+b,c,⟨w,a,b,ha,hb,le_rfl⟩,hc,by omega⟩

theorem tr_mul (A B : Matrix) : tr (mul A B) = mul (tr B) (tr A) := by
  funext x y k
  apply propext
  constructor <;> rintro ⟨z,a,b,ha,hb,hk⟩
  · exact ⟨z,b,a,hb,ha,by omega⟩
  · exact ⟨z,b,a,hb,ha,by omega⟩

theorem leg_append (r s : History) : Leg (r++s) = mul (Leg r) (Leg s) := by
  funext x y k
  apply propext
  constructor
  · rintro ⟨w,p,h,e⟩
    obtain ⟨u,v,rfl,hu,hv⟩ := p.split
    rw [endpoint_append] at h
    rw [score_append] at e
    exact ⟨_,_,_,⟨u,hu,rfl,le_rfl⟩,⟨v,hv,h,le_rfl⟩,e⟩
  · rintro ⟨z,a,b,ha,hb,hk⟩
    obtain ⟨w,p,h,e⟩ := ha.append hb
    exact ⟨w,p,h,hk.trans e⟩

def bracket (x y : ℤ) (k : ℕ) := Leg [x] x y k

theorem step_iff (x y : ℤ) (k : ℕ) :
    bracket x y k ↔ (y = x ∧ k ≤ 1) ∨ (y = x-1 ∧ k = 0) ∨ (y = x+1 ∧ k = 0) := by
  constructor
  · rintro ⟨w,p,e,h⟩
    cases p with
    | skip h _ => exact (h rfl).elim
    | act a p =>
      cases p
      cases a <;> simp only [endpoint, score, Move.dest, Move.reward] at * <;> omega
  · rintro (⟨rfl,h⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨[.stay],Path.act _ (.nil _),rfl,h⟩
    · exact ⟨[.left],Path.act _ (.nil _),rfl,le_rfl⟩
    · exact ⟨[.right],Path.act _ (.nil _),rfl,le_rfl⟩

theorem tr_bracket : tr bracket = bracket := by
  funext x y k
  apply propext
  rw [tr,step_iff,step_iff]
  omega

theorem push_step (i x y : ℤ) (k : ℕ) (h : mul bracket (Leg [i]) x y k) :
    mul bracket (Leg [i]) y x k := by
  obtain ⟨z,a,b,ha,hb,hk⟩ := h
  by_cases he : z = i
  · subst z
    change bracket i y b at hb
    rw [← tr_bracket] at ha hb
    exact ⟨i,b,a,hb,ha,by omega⟩
  · obtain ⟨w,p,e,hl⟩ := hb
    cases p with
    | skip h p =>
      cases p
      change z = y at e
      change b ≤ 0 at hl
      subst y
      rw [← tr_bracket] at ha
      exact ⟨x,a,0,ha,Leg.wait _ _,by omega⟩
    | act _ _ => exact (he rfl).elim

theorem ring_eq (i : ℤ) : mul bracket (Leg [i]) = tr (mul bracket (Leg [i])) := by
  funext x y k
  exact propext ⟨push_step _ _ _ _,push_step _ _ _ _⟩

theorem bracket_nil : mul bracket (Leg []) = bracket := by
  funext x y k
  apply propext
  constructor
  · rintro ⟨z,a,b,ha,⟨w,p,e,hb⟩,hk⟩
    cases p
    change z = y at e
    change b ≤ 0 at hb
    subst y
    rw [step_iff] at *
    omega
  · exact fun h => ⟨y,k,0,h,Leg.wait _ _,le_rfl⟩

theorem finite_reversal (r : History) : mul bracket (Leg r) = tr (mul bracket (Leg r.reverse)) := by
  induction r with
  | nil => rw [List.reverse_nil,bracket_nil,tr_bracket]
  | cons i r ih =>
    rw [List.reverse_cons,show i::r = [i]++r from rfl,leg_append,leg_append,← assoc,
      ring_eq,tr_mul,tr_bracket,assoc,ih,← tr_mul,assoc]

end KPZ.Reversal
