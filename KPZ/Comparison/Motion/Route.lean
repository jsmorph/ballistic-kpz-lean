module

public import KPZ.Comparison.Motion.Compact

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}

structure Problem (S : Set ℝ) (n : ℝ≥0) (A a d : ℝ) (i o : ℤ) (ρ : Timeline)
    : Prop extends Slab S n a d where
  long : (n:ℝ) ≤ A*(d-a)
  initial : Near n A i
  path : reaches false (ρ (a,d)) i o
  bound : ∃ j, Near n A j ∧ passage a d i o ρ ≤ passage a d i j ρ + 2*beta n

theorem Problem.fixed (h : Compact S n A a d i o) (hp : reaches false (ρ (a,d)) i o) :
    Problem S n A a d i o ρ :=
  ⟨h.toSlab,h.long,h.leftSite,hp,o,h.rightSite,
    le_add_of_nonneg_right (mul_nonneg zero_le_two (beta_pos _).le)⟩

theorem Problem.free (h : Slab S n a d) (hl : (n:ℝ) ≤ A*(d-a)) (hi : Near n A i)
    (hp : reaches false (ρ (a,d)) i o)
    (hc : passage a d i o ρ ≤ passage a d i i ρ + 2*beta n) :
    Problem S n A a d i o ρ := ⟨h,hl,hi,hp,i,hi,hc⟩

theorem Problem.mono (h : Problem S n A a d i o ρ) {V : Set ℝ} (hS : S ⊆ V) :
    Problem V n A a d i o ρ := ⟨h.toSlab.mono hS,h.long,h.initial,h.path,h.bound⟩

structure Route (a d : ℝ) (i o : ℤ) (ρ : Timeline) : Prop where
  time : a ≤ d
  path : reaches false (ρ (a,d)) i o
  at_equal : a = d → i = o ∧ passage a d i o ρ = 0

theorem Route.strict (h : a < d) (hi : reaches false (ρ (a,d)) i o) :
    Route a d i o ρ := ⟨h.le,hi,fun he => (h.ne he).elim⟩

theorem Route.wait (hc : Coherent S ρ) (ha : a ∈ S) (hd : d ∈ S) (h : a ≤ d) (i : ℤ) :
    Route a d i i ρ := by
  refine ⟨h,hc.wait ha hd i,?_⟩
  rintro rfl
  have h₁ := hc.vertical ha ha ha le_rfl le_rfl i
  exact ⟨rfl,by linarith only [h₁,passage_le (le_refl a) i i ρ]⟩

theorem Route.append (hi : Route a d i j ρ) (ho : Route d e j o ρ)
    (hc : Coherent S ρ) (ha : a ∈ S) (hd : d ∈ S) (he : e ∈ S) :
    Route a e i o ρ ∧ passage a e i o ρ ≤ passage a d i j ρ + passage d e j o ρ := by
  obtain ⟨hh,h₀⟩ := hc.combine ha hd he hi.time ho.time hi.path ho.path
  rcases hi.time.eq_or_lt with h|h
  · obtain ⟨rfl,_⟩ := hi.at_equal h
    subst d
    exact ⟨ho,h₀⟩
  exact ⟨.strict (h.trans_le ho.time) hh,h₀⟩

theorem Route.split (hi : Route a e i o ρ) (hc : Coherent S ρ) (ha : a ∈ S)
    (hd : d ∈ S) (he : e ∈ S) (h : a ≤ d) (h' : d ≤ e) :
    ∃ j, Route a d i j ρ ∧ Route d e j o ρ ∧
      passage a e i o ρ = passage a d i j ρ + passage d e j o ρ := by
  rcases h.eq_or_lt with rfl|h
  · have h₀ := Route.wait hc ha ha le_rfl i
    exact ⟨i,h₀,hi,by rw [(h₀.at_equal rfl).2,zero_add]⟩
  rcases h'.eq_or_lt with rfl|h'
  · have h₀ := Route.wait hc hd hd le_rfl o
    exact ⟨o,hi,h₀,by rw [(h₀.at_equal rfl).2,add_zero]⟩
  obtain ⟨j,h₁,h₂,h₃⟩ := hc.split ha hd he h.le h'.le hi.path
  exact ⟨j,.strict h h₁,.strict h' h₂,h₃⟩

def Localized (S : Set ℝ) (n : ℝ≥0) (A R : ℝ) (ρ : Timeline) :=
  ∀ {a d : ℝ} {i o : ℤ}, Problem S n A a d i o ρ →
    Near n R i ∧ Near n R o ∧ ∀ u ∈ S, ∀ j, Route a u i j ρ → Route u d j o ρ →
      passage a u i j ρ + passage u d j o ρ ≤ passage a d i o ρ + 2*beta n → Near n R j

end
end KPZ.Comparison.Motion
