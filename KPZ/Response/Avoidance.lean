module

public import KPZ.Response.Canonical
public import KPZ.Targets

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Harris
open scoped ENNReal

namespace Exposure

/-- An encounter before or after a clock decision, including the two
endpoints of a temporal interval. -/
def Meets (x : ℤ) (w : List Move) (y : ℤ) (u : List Move) (r : History) : Prop :=
  ∃ p s a b c d z, r = p ++ s ∧ w = a ++ b ∧ u = c ++ d ∧
    Path p x a ∧ Path p y c ∧ endpoint x a = z ∧ endpoint y c = z ∧
    Path s z b ∧ Path s z d

variable {x y : ℤ} {w u a c : List Move} {r p : History}

theorem Meets.start (hw : Path r x w) (hu : Path r x u) : Meets x w x u r :=
  ⟨[],r,[],w,[],u,x,rfl,rfl,rfl,.nil _,.nil _,rfl,rfl,hw,hu⟩

theorem Meets.prepend (ha : Path p x a) (hc : Path p y c)
    (h : Meets (endpoint x a) w (endpoint y c) u r) :
    Meets x (a ++ w) y (c ++ u) (p ++ r) := by
  obtain ⟨q,s,b,d,e,f,z,rfl,rfl,rfl,hb,he,h₁,h₂,hd,hf⟩ := h
  exact ⟨p ++ q,s,a ++ b,d,c ++ e,f,z,(List.append_assoc ..).symm,
    (List.append_assoc ..).symm,(List.append_assoc ..).symm,ha.append hb,hc.append he,
    (endpoint_append ..).trans h₁,(endpoint_append ..).trans h₂,hd,hf⟩

theorem Meets.append (h : Meets x w y u r)
    (ha : Path p (endpoint x w) a) (hc : Path p (endpoint y u) c) :
    Meets x (w ++ a) y (u ++ c) (r ++ p) := by
  obtain ⟨q,s,b,d,e,f,z,rfl,rfl,rfl,hb,he,h₁,h₂,hd,hf⟩ := h
  rw [endpoint_append,h₁] at ha
  rw [endpoint_append,h₂] at hc
  exact ⟨q,s ++ p,b,d ++ a,e,f ++ c,z,List.append_assoc ..,List.append_assoc ..,
    List.append_assoc ..,hb,he,h₁,h₂,hd.append ha,hf.append hc⟩

theorem unobserved_skip {i : ℤ} (hi : i ≠ x) (w : List Move) (r : History) :
    unobserved x w (i::r) = i :: unobserved x w r := by
  cases w <;> simp [unobserved,hi]

theorem avoiding (hw : Path r x w) (hu : Path r y u) (h : ¬Meets x w y u r) :
    Path (unobserved x w r) y u := by
  induction r generalizing x y w u with
  | nil => cases hw; exact hu
  | cons i r ih =>
    have hxy : x ≠ y := by rintro rfl; exact h (.start hw hu)
    cases hw with
    | skip hi hw =>
      rw [unobserved_skip hi]
      have h₁ : Path [i] x [] := .skip hi (.nil _)
      cases hu with
      | skip hj hu =>
        have h₂ : Path [i] y [] := .skip hj (.nil _)
        exact .skip hj (ih hw hu fun hm => h (.prepend h₁ h₂ hm))
      | act b hu =>
        have h₂ : Path [i] i [b] := .act b (.nil _)
        exact .act b (ih hw hu fun hm => h (.prepend h₁ h₂ hm))
    | act a hw =>
      simp only [unobserved,ite_true]
      cases hu with
      | skip hj hu =>
        have h₁ : Path [i] i [a] := .act a (.nil _)
        have h₂ : Path [i] y [] := .skip hj (.nil _)
        exact ih hw hu fun hm => h (.prepend h₁ h₂ hm)
      | act => exact (hxy rfl).elim

def possible (R : ℤ → ℤ → ℕ → Prop) : Set History :=
  {r | ∃ y u, Path r y u ∧ R y (endpoint y u) (score u)}

def disjoint (x : ℤ) (w : List Move) (R : ℤ → ℤ → ℕ → Prop) : Set History :=
  {r | ∃ y u, Path r y u ∧ R y (endpoint y u) (score u) ∧ ¬Meets x w y u r}

variable {R : ℤ → ℤ → ℕ → Prop}

theorem possible_increasing (h : ∀ y z, Monotone (R y z)) :
    Increasing ((possible R).indicator (1 : History → ℝ≥0∞)) := by
  intro r s hrs
  by_cases hr : r ∈ possible R
  · have hs : s ∈ possible R := by
      obtain ⟨y,u,hu,he⟩ := hr
      obtain ⟨v,hv,he',hg,_⟩ := hu.insert hrs
      exact ⟨y,v,hv,he'.symm ▸ h y _ hg he⟩
    simp [hr,hs]
  · simp [hr]

theorem measurable_history (S : Set History) : MeasurableSet S :=
  (Set.to_countable S).measurableSet

/-- One interval of the exposure comparison for prescribed endpoints,
starting windows, and lower score thresholds. -/
theorem selected_avoidance (B : Box) (t : ℝ≥0) (pay : ℤ → ℝ) (x : ℤ) (w : List Move)
    (h : ∀ y z, Monotone (R y z)) :
    historyLaw B t ({r | Selected pay x w r} ∩ disjoint x w R) ≤
      historyLaw B t (possible R) * historyLaw B t {r | Selected pay x w r} := by
  have H := expose B t (observed_selected pay x w)
    (fun r => Set.indicator_le (s := possible R) (f := (1 : History → ℝ≥0∞))
      (g := 1) (fun _ _ => le_rfl) r) (possible_increasing h)
  rw [lintegral_indicator_one (measurable_history _),
    lintegral_indicator_one (measurable_history _)] at H
  refine le_trans ?_ H
  rw [← lintegral_indicator_one (measurable_history _)]
  apply lintegral_mono
  apply Set.indicator_le
  rintro r ⟨hr,y,u,hu,hR,hm⟩
  have h₁ : unobserved x w r ∈ possible R := ⟨y,u,avoiding hr.1 hu hm,hR⟩
  simp [h₁,hr]

end Exposure

end Response

end
end KPZ
