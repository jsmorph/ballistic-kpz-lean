module

public import KPZ.Avoidance.Pair
public import KPZ.Comparison.Shape.Finite
public import KPZ.Fields.PanelFar

@[expose] public section

namespace KPZ.Avoidance

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Comparison.Shape Intervals Comparison.Endpoint Comparison.Motion Fields

variable {S : Set ℝ} {T : ℝ≥0} {m q a d : ℝ} {x y : ℤ} {ρ : Timeline}

def AllPairs (q m : ℝ) (T : ℝ≥0) (ρ : Timeline) :=
  ∀ a d : ℕ, (a:ℝ) ≤ T+1 → (d:ℝ) ≤ T+1 →
    ∀ x y : ℤ, |(x:ℝ)| ≤ maxSpeed*T → |(y:ℝ)| ≤ maxSpeed*T →
      Pair q m x y (duration a d) (ρ (a,d))

def gridFactor := 7 * 4^2 * (2*maxSpeed+1)^2

theorem all_pairs (hq : q < 1) :
    ∀ᶠ m : ℝ in atTop, ∀ T : ℝ≥0, 1 ≤ T →
      Except process (gridFactor*(T:ℝ)^4*rate m) (AllPairs q m T) := by
  filter_upwards [pair hq] with m hm T hT
  let A := Finset.range (⌊(T:ℝ)⌋₊+3)
  let X := rangeBox maxSpeed T
  let I := (A ×ˢ A) ×ˢ (X ×ˢ X)
  let P := fun p : (ℕ × ℕ) × ℤ × ℤ => fun ρ : Timeline =>
    Pair q m p.2.1 p.2.2 (duration p.1.1 p.1.2) (ρ (p.1.1,p.1.2))
  have he : ∀ p ∈ I, Except process (7*rate m) (P p) :=
    fun _ _ => (hm _ _ _).pull (clock_law _ _)
  have ha : ∀ a : ℕ, (a:ℝ) ≤ T+1 → a ∈ A := by
    intro a h
    rw [Finset.mem_range]
    exact_mod_cast (by push_cast; linarith [Nat.lt_floor_add_one (T:ℝ)] :
      (a:ℝ) < (↑(⌊(T:ℝ)⌋₊+3:ℕ):ℝ))
  refine ((finite_union I P he).imp (Q := AllPairs q m T) ?_).mono ?_
  · intro ρ h a d ha' hd x y hx hy
    exact h ((a,d),x,y) (Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha _ ha',ha _ hd⟩,Finset.mem_product.mpr ⟨range_mem hx,range_mem hy⟩⟩)
  have hA : (A.card:ℝ) ≤ 4*T := by
    rw [Finset.card_range]; push_cast
    linarith [Nat.floor_le T.coe_nonneg,show (1:ℝ) ≤ T by exact_mod_cast hT]
  have hX := range_size hT maxSpeed_pos.le
  have hi : (I.card:ℝ) ≤ (4*T)^2 * ((2*maxSpeed+1)*T)^2 := by
    simp only [I,Finset.card_product,Nat.cast_mul,sq]
    have := maxSpeed_pos
    gcongr
  calc
    _ ≤ (4*T)^2 * ((2*maxSpeed+1)*T)^2 * (7*rate m) :=
      mul_le_mul_of_nonneg_right hi (by have := rate_pos m; positivity)
    _ = _ := by unfold gridFactor; ring

structure Ready (S : Set ℝ) (T : ℝ≥0) (m q : ℝ) (ρ : Timeline) : Prop where
  grid : Grid S T
  coherent : Coherent S ρ
  bound : Restricted T (ρ (0,T))
  pairs : AllPairs q m T ρ

theorem Ready.site (h : Ready S T m q ρ) (ha : a ∈ S) (ht : a ≤ T)
    (hr : Route 0 a 0 x ρ) : |(x:ℝ)| ≤ maxSpeed*T := by
  have he := hr.append (Route.wait h.coherent ha h.grid.last ht x)
    h.coherent h.grid.zero ha h.grid.last
  exact h.bound x he.1.path

theorem ready (hq : q < 1) :
    ∀ᶠ m : ℝ in atTop, ∀ T : ℝ≥0, 1 ≤ T → ∀ S, S.Countable → Grid S T →
      Except process (exp (-T) + gridFactor*(T:ℝ)^4*rate m) (Ready S T m q) := by
  filter_upwards [all_pairs hq] with m hm T ht S hS hg
  have hr : Except (clocks T) (exp (-T)) (Restricted T) := restricted_estimate T
  have hw : MeasurePreserving (fun ρ : Timeline => ρ (0,T)) process (clocks T) := by
    simpa [duration] using clock_law 0 (T:ℝ)
  exact ((hr.pull hw).and (hm T ht)).eventually ((coherent hS).mono fun _ hc h =>
    ⟨hg,hc,h.1,h.2⟩)

end
end KPZ.Avoidance
