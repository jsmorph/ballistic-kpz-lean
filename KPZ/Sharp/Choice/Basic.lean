module

public import KPZ.Sharp.Output.Mean
public import KPZ.Sharp.Menu

@[expose] public section

namespace KPZ.Sharp.Choice

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Output ProbabilityTheory

structure Primary (g : Grid) (c : Setup) (b C : ℝ) where
  frame : FrameAt g c
  center : |b| ≤ 2
  m : Inputs → Marked
  point : Measurable (fun ω => (m ω).point)
  uses : Uses (box c.f 0 1000) (fun ω => (m ω).point)
  value : Regular c.Λ (fun ω => (m ω).value)
  near : ∀ ω, |time c (m ω).point-b| ≤ 1/10
  Y : Inputs → ℝ
  ordinary : ∀ ω, Spend g c b ω (m ω) (slotMark c m 1 ω) (Y ω)
  nonneg : ∀ ω, 0 ≤ Y ω
  small : Small c.Λ Y C
  localize : Uses (box c.f 0 1500) Y

def ends (c : Setup) := box c.f 0 1500 ∪ box c.f (slot c Output.width) 1500

variable {g : Grid} {c : Setup} {b C A B J δ ζ : ℝ}

structure Plan (p : Primary g c b C) (A B J δ ζ : ℝ) where
  X : Inputs → ℝ
  low : ∀ ω, -B ≤ X ω
  regular : Regular c.Λ X
  mean : (∫ ω, X ω ∂inputs c.Λ) ≤ ζ
  usual : ∀ ω, p.Y ω ≤ A → Spend g c b ω (p.m ω) (slotMark c p.m 1 ω) (X ω)
  fail : Inputs → Prop
  measurable : Measurable fail
  localized : Uses (ends c) fail
  rare : (inputs c.Λ).real {ω | fail ω} ≤ δ
  W : Inputs → ℝ
  nonneg : ∀ ω, 0 ≤ W ω
  small : Small c.Λ W J
  independent : IndepFun (fun ω => p.Y (later c 8000 ω)) W (inputs c.Λ)
  detour : ∀ ω, ¬fail ω → Spend g c b ω (p.m ω) (slotMark c p.m Output.width ω) (W ω)

namespace Primary

variable (p : Primary g c b C) (A : ℝ)

def flag (ω : Inputs) := A < p.Y ω

def prob := (inputs c.Λ).real {ω | p.flag A ω}

def start (ω : Inputs) := p.flag A (later c 8000 ω) ∧
  ∀ j : ℤ, -12000 ≤ j → j < 8000 → ¬p.flag A (later c j ω)

theorem flag_measurable : Measurable (p.flag A) := measurable_const.lt p.small.meas

theorem flag_uses : Uses (box c.f 0 1500) (p.flag A) := p.localize.comp (A < ·)

theorem start_measurable : Measurable (p.start A) :=
  ((p.flag_measurable A).comp (later_law _ _).measurable).and
    (Measurable.forall fun _ => Measurable.forall fun _ => Measurable.forall fun _ =>
      ((p.flag_measurable A).comp (later_law _ _).measurable).not)

theorem start_uses : Uses (box c.f 0 100000) (p.start A) := by
  intro ω η he
  have hh (j : ℤ) (hl : -12000 ≤ j) (hu : j ≤ 8000) :
      p.flag A (later c j ω) = p.flag A (later c j η) :=
    (slot_near (p.flag_uses A) (S := 12000) (i := j) (by rw [abs_le]; omega)).mono
      (box_mono c.drift.le (by decide)) ω η he
  rw [start,start,hh 8000 (by decide) le_rfl]
  exact propext (and_congr_right' (forall_congr' fun j => forall_congr' fun hl =>
    forall_congr' fun hu => not_congr (Iff.of_eq (hh j hl hu.le))))

theorem start_iff (ω : Inputs) (i : ℤ) :
    p.start A (later c i ω) ↔ p.flag A (later c (i+8000) ω) ∧
    ∀ j : ℤ, i-12000 ≤ j → j < i+8000 → ¬p.flag A (later c j ω) := by
  rw [start,later_add,add_comm 8000]
  refine and_congr_right' ⟨?_,?_⟩
  · intro h j hl hu
    simpa only [later_add,sub_add_cancel] using h (j-i) (by omega) (by omega)
  intro h j hl hu
  rw [later_add]
  exact h _ (by omega) (by omega)

def groups : Groups c where
  start := p.start A
  meas := p.start_measurable A
  localize := p.start_uses A
  separate ω i j hi hj he := by
    rw [p.start_iff] at hi hj
    by_contra! h
    unfold Output.width at h
    exact hj.2 (i+8000) (by omega) (by omega) hi.1

def route : Route g c b where
  frame := p.frame
  center := p.center
  groups := p.groups A
  m := p.m
  point := p.point
  uses := p.uses
  value := p.value
  near := p.near
  single ω := ⟨_,p.ordinary ω⟩

end Primary

end
end KPZ.Sharp.Choice
