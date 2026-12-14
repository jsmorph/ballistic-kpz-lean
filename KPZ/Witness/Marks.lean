module

public import KPZ.Witness.Pieces
public import KPZ.Strip

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

structure Mark where
  raw : History
  play : List Move
  small : raw.length ≤ 1
  legal : play.length ≤ raw.length

def plays (w : List Mark) := w.flatMap Mark.play
def net (w : List Mark) := disp (plays w)
def gain (w : List Mark) := score (plays w)

@[simp] theorem net_nil : net [] = 0 := rfl
@[simp] theorem gain_nil : gain [] = 0 := rfl

theorem net_cons (p : Mark) (w : List Mark) :
    net (p::w) = disp p.play + net w := by
  simp [net,plays]

theorem gain_cons (p : Mark) (w : List Mark) :
    gain (p::w) = score p.play + gain w := by
  simp [gain,plays,score_append]

theorem net_append (u v : List Mark) : net (u++v) = net u + net v := by
  simp [net,plays]

theorem gain_append (u v : List Mark) : gain (u++v) = gain u + gain v := by
  simp [gain,plays,score_append]

theorem Mark.bound (p : Mark) : (disp p.play).natAbs + score p.play ≤ 1 := by
  simpa [disp] using (decision_bound 0 p.play).trans (p.legal.trans p.small)

theorem Mark.step (p : Mark) : |(disp p.play : ℝ)| ≤ 1 := by
  have hb := p.bound
  have h : |disp p.play| ≤ 1 := by rw [abs_le]; omega
  exact_mod_cast h

def Run : ℤ → List Mark → Prop
  | _, [] => True
  | x, p::w => Path p.raw x p.play ∧ Run (x + disp p.play) w

variable {x y : ℤ} {k : ℕ} {u v w : List Mark}

theorem Run.split (h : Run x (u++v)) : Run x u ∧ Run (x+net u) v := by
  induction u generalizing x with
  | nil => simpa [Run]
  | cons p u ih =>
    simp only [List.cons_append,Run,net_cons,← add_assoc] at *
    exact ⟨⟨h.1,(ih h.2).1⟩,(ih h.2).2⟩

theorem Run.middle (h : Run x (u++w++v)) : Run (x+net u) w :=
  h.split.1.split.2

theorem mark_path {rs : List History} {p : List Move}
    (h : Path rs.flatten x p) (hsmall : ∀ r ∈ rs, r.length ≤ 1) :
    ∃ w, Run x w ∧ w.map Mark.raw = rs ∧ plays w = p := by
  induction rs generalizing x p with
  | nil =>
    cases h
    exact ⟨[],trivial,rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨p,q,rfl,hp,hq⟩ := h.split
    rw [endpoint_disp] at hq
    obtain ⟨w,hw,he,hp'⟩ := ih hq (fun t ht => hsmall _ (List.mem_cons_of_mem _ ht))
    let a : Mark := ⟨r,p,hsmall _ List.mem_cons_self,hp.length_le⟩
    exact ⟨a::w,⟨hp,hw⟩,by rw [List.map_cons,he],
      by simp [plays,a] at hp' ⊢; exact hp'⟩

theorem mark_leg {rs : List History} (h : Leg rs.flatten x y k)
    (hsmall : ∀ r ∈ rs, r.length ≤ 1) :
    ∃ w, Run x w ∧ w.map Mark.raw = rs ∧ x + net w = y ∧ k ≤ gain w := by
  obtain ⟨p,hp,rfl,hk⟩ := h
  obtain ⟨w,hw,he,rfl⟩ := mark_path hp hsmall
  exact ⟨w,hw,he,(endpoint_disp _ _).symm,hk⟩

theorem short_restrict {r : History} {p : List Move} {B : Box}
    (h : Path r x p) (hs : r.length ≤ 1) (hx : x ∈ B) :
    Path (restrict B r) x p := by
  cases h with
  | nil => exact .nil _
  | @skip i x r p hi h =>
    simp at hs
    subst r
    cases h
    by_cases hb : i ∈ B
    · simpa [restrict,hb] using (Path.skip hi (.nil x))
    · simpa [restrict,hb] using Path.nil x
  | act m h =>
    simp at hs
    simpa [restrict,hx,hs] using (Path.act m h)

def trace (B : ℕ → Box) : ℕ → List History → History
  | _, [] => []
  | a, r::rs => restrict (B a) r ++ trace B (a+1) rs

theorem trace_append (B : ℕ → Box) (a : ℕ) (rs ts : List History) :
    trace B a (rs++ts) = trace B a rs ++ trace B (a+rs.length) ts := by
  induction rs generalizing a with
  | nil => simp [trace]
  | cons r rs ih =>
    simp only [List.cons_append,trace,ih,List.append_assoc,List.length_cons]
    rw [show a+1+rs.length = a+(rs.length+1) by omega]

theorem Run.restrict_leg {B : ℕ → Box} {a : ℕ} (h : Run x w)
    (hb : ∀ u v : List Mark, w = u++v → x+net u ∈ B (a+u.length)) :
    Leg (trace B a (w.map Mark.raw)) x (x+net w) (gain w) := by
  induction w generalizing a x with
  | nil => simpa [trace] using Leg.wait [] x
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := h
    have h₁ : Leg (restrict (B a) p.raw) x (x+disp p.play) (score p.play) :=
      ⟨p.play,short_restrict hp p.small (by simpa using hb [] (p::w) rfl),endpoint_disp _ _,le_rfl⟩
    have h₂ := ih (a := a+1) hw (by
      intro u v he
      rw [show a+1+u.length = a+(u.length+1) by omega]
      simpa [net_cons,add_assoc] using hb (p::u) v (by rw [he]; rfl))
    simpa [net_cons,gain_cons,trace,add_assoc] using h₁.append h₂

end
end KPZ.Witness
