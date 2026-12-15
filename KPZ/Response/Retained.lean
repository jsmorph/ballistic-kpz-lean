module

public import KPZ.Paths
public import KPZ.Words

@[expose] public section

namespace KPZ.Response.Exposure

/-- The shorter history keeps all rings encountered by the specified path.
Only rings away from its current site may be omitted. -/
inductive Retained : ℤ → List Move → History → History → Prop where
  | nil (x : ℤ) : Retained x [] [] []
  | skip {i x w r s} (hi : i ≠ x) (h : Retained x w r s) : Retained x w (i::r) (i::s)
  | omitRing {i x w r s} (hi : i ≠ x) (h : Retained x w r s) : Retained x w r (i::s)
  | act {x w r s} (a : Move) (h : Retained (a.dest x) w r s) :
      Retained x (a::w) (x::r) (x::s)

def unobserved : ℤ → List Move → History → History
  | _,[],r => r
  | _,_::_,[] => []
  | x,a::w,i::r =>
    if i = x then unobserved (a.dest x) w r else i :: unobserved x (a::w) r

variable {x : ℤ} {w : List Move} {a : Move} {p q r s : History}

theorem Retained.refl (h : Path r x w) : Retained x w r r := by
  induction h with
  | nil x => exact .nil x
  | skip hi _ ih => exact .skip hi ih
  | act a _ ih => exact .act a ih

theorem Retained.paths (h : Retained x w r s) : Path r x w ∧ Path s x w := by
  induction h with
  | nil x => exact ⟨.nil _,.nil _⟩
  | skip hi _ ih => exact ⟨.skip hi ih.1,.skip hi ih.2⟩
  | omitRing hi _ ih => exact ⟨ih.1,.skip hi ih.2⟩
  | act a _ ih => exact ⟨.act a ih.1,.act a ih.2⟩

theorem Retained.sublist (h : Retained x w r s) : r.Sublist s := by
  induction h with
  | nil => exact .slnil
  | skip _ _ ih | act _ _ ih => exact ih.cons_cons _
  | omitRing _ _ ih => exact ih.cons _

theorem Retained.front (h : Retained x w r s) (hp : p.Sublist q) (hx : x ∉ q) :
    Retained x w (p ++ r) (q ++ s) := by
  induction hp with
  | slnil => exact h
  | cons i _ ih =>
    exact .omitRing (fun he => hx (List.mem_cons.mpr (.inl he.symm)))
      (ih (fun h' => hx (List.mem_cons.mpr (.inr h'))))
  | cons_cons i _ ih =>
    exact .skip (fun he => hx (List.mem_cons.mpr (.inl he.symm)))
      (ih (fun h' => hx (List.mem_cons.mpr (.inr h'))))

theorem Retained.empty (hp : p.Sublist q) (hx : x ∉ q) : Retained x [] p q := by
  simpa using (Retained.nil x).front hp hx

theorem unobserved_front (hx : x ∉ p) (a : Move) (w : List Move) (r : History) :
    unobserved x (a::w) (p ++ x::r) = p ++ unobserved (a.dest x) w r := by
  induction p with
  | nil => simp [unobserved]
  | cons i p ih =>
    simp only [List.mem_cons,not_or] at hx
    simp [unobserved,Ne.symm hx.1,ih hx.2]

theorem unvisited (h : Path r x []) : x ∉ r := by
  induction r with
  | nil => simp
  | cons i r ih =>
    cases h with
    | skip hi h => simp [Ne.symm hi,ih h]

theorem first_occurs (h : Path r x (a::w)) : x ∈ r := by
  induction r with
  | nil => cases h
  | cons i r ih =>
    cases h with
    | skip _ h => exact List.mem_cons.mpr (Or.inr (ih h))
    | act => exact List.mem_cons_self

theorem skip_front (h : Path (p ++ x::r) x (a::w)) (hx : x ∉ p) :
    Path r (a.dest x) w := by
  induction p with
  | nil =>
    cases h with
    | skip hn => exact False.elim (hn rfl)
    | act _ h => exact h
  | cons i p ih =>
    simp only [List.mem_cons,not_or] at hx
    cases h with
    | skip _ h => exact ih h hx.2
    | act => exact False.elim (hx.1 rfl)

end KPZ.Response.Exposure
