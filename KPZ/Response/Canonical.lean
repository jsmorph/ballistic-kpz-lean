module

public import KPZ.Response.Exposure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Harris
open scoped ENNReal

namespace Exposure

theorem move_injective : Function.Injective (Move.dest 0) := by
  intro a b h
  cases a <;> cases b <;> simp [Move.dest] at *

scoped instance : Finite Move := by
  rw [← Set.finite_univ_iff]
  apply ((Set.finite_singleton Move.stay).insert Move.left |>.insert Move.right).subset
  intro a _
  cases a <;> simp

theorem finite_paths (r : History) (x : ℤ) : {w | Path r x w}.Finite := by
  induction r generalizing x with
  | nil =>
    apply (Set.finite_singleton []).subset
    intro w h
    cases h
    rfl
  | cons i r ih =>
    by_cases hi : i = x
    · subst i
      apply (Set.finite_iUnion (fun a : Move =>
        (ih (a.dest x)).image (List.cons a))).subset
      intro w h
      cases h with
      | skip ne _ => exact (ne rfl).elim
      | act a h => exact Set.mem_iUnion.mpr ⟨a,_,h,rfl⟩
    · apply (ih x).subset
      intro w h
      cases h with
      | skip _ h => exact h
      | act => exact (hi rfl).elim

def priority (pay : ℤ → ℝ) (x : ℤ) (w : List Move) : ℝ ×ₗ ℤ ×ₗ List ℤ :=
  toLex (score w + pay (endpoint x w), toLex (endpoint x w, w.map (Move.dest 0)))

def Selected (pay : ℤ → ℝ) (x : ℤ) (w : List Move) (r : History) : Prop :=
  Path r x w ∧ ∀ u, Path r x u → priority pay x u ≤ priority pay x w

variable {x : ℤ} {pay : ℤ → ℝ} {w u : List Move} {r s : History}

theorem selected_exists (pay : ℤ → ℝ) (x : ℤ) (r : History) :
    ∃ w, Selected pay x w r := by
  have hf := finite_paths r x
  obtain ⟨w,hw,_⟩ := best_attained r x
  obtain ⟨u,hu,h⟩ := hf.toFinset.exists_max_image (priority pay x)
    ⟨w,hf.mem_toFinset.mpr hw⟩
  exact ⟨u,hf.mem_toFinset.mp hu,fun v hv => h v (hf.mem_toFinset.mpr hv)⟩

theorem Selected.unique (h : Selected pay x w r) (h' : Selected pay x u r) : w = u := by
  have he := le_antisymm (h'.2 w h.1) (h.2 u h'.1)
  exact move_injective.list_map (congrArg (fun p => (ofLex (ofLex p).2).2) he)

theorem Selected.free (h : Selected 0 x w r) : score w = best r x ∧
    ∀ u, Path r x u → score u = best r x → endpoint x u ≤ endpoint x w := by
  have hp (u : List Move) (hu : Path r x u) : score u < score w ∨
      score u = score w ∧ (endpoint x u < endpoint x w ∨
        endpoint x u = endpoint x w ∧ u.map (Move.dest 0) ≤ w.map (Move.dest 0)) := by
    simpa [priority,Prod.Lex.le_iff] using h.2 u hu
  obtain ⟨u,hu,he⟩ := best_attained r x
  have hw := h.1.le_best
  have hs := hp u hu
  refine ⟨by omega,?_⟩
  intro v hv he'
  have := hp v hv
  omega

theorem preserve_or_gain (h : Path r x w) (hs : r.Sublist s) :
    Path s x w ∨ ∃ u, Path s x u ∧ endpoint x u = endpoint x w ∧ score w < score u := by
  induction hs generalizing x w with
  | slnil => exact .inl h
  | cons i hs ih =>
    by_cases hi : i = x
    · subst i
      obtain ⟨u,hu,he,hg,_⟩ := h.insert hs
      exact .inr ⟨.stay::u,.act .stay hu,he,by simp [score, Move.reward]; omega⟩
    rcases ih h with hp|⟨u,hu,he,hg⟩
    · exact .inl (.skip hi hp)
    · exact .inr ⟨u,.skip hi hu,he,hg⟩
  | cons_cons i _ ih =>
    cases h with
    | skip hi h =>
      rcases ih h with hp|⟨u,hu,he,hg⟩
      · exact .inl (.skip hi hp)
      · exact .inr ⟨u,.skip hi hu,he,hg⟩
    | act a h =>
      rcases ih h with hp|⟨u,hu,he,hg⟩
      · exact .inl (.act a hp)
      · exact .inr ⟨a::u,.act a hu,he,Nat.add_lt_add_left hg _⟩

theorem Selected.delete (h : Selected pay x w s) (hr : Retained x w r s) :
    Selected pay x w r := by
  refine ⟨hr.paths.1,?_⟩
  intro u hu
  rcases preserve_or_gain hu hr.sublist with hu'|⟨v,hv,he,hg⟩
  · exact h.2 u hu'
  refine le_trans ?_ (h.2 v hv)
  apply Prod.Lex.le_iff.mpr
  left
  simp [priority,he,hg]

theorem observed_selected (pay : ℤ → ℝ) (x : ℤ) (w : List Move) :
    Observed x w ({r | Selected pay x w r}.indicator (1 : History → ℝ≥0∞)) where
  bounded r := by simp [Set.indicator]; split <;> simp
  path r hr := by
    by_cases hs : Selected pay x w r
    · exact hs.1
    · simp [Set.indicator,hs] at hr
  decreases r s hrs := by
    by_cases hs : Selected pay x w s
    · simp [Set.indicator,hs,hs.delete hrs]
    · simp [Set.indicator,hs]

end Exposure

end Response

end
end KPZ
