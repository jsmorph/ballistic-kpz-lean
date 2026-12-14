module

public import KPZ.Local.Marks
public import KPZ.Road.Trace

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Vertex

variable {f : Frame} {Λ n m : ℕ} {a b : Point} {r : Rule f} {l : Label f} {β : ℝ}

namespace Label

def route (l : Label f) (a : Point) := l.rule.atPoint a

def next (l : Label f) (a : Point) := l.frame.period + a

def vertex (l : Label f) (a : Point) (ω : Inputs) :=
  Vertex.site a.1 ((l.route a).site ω a.1)

def Visits (l : Label f) (a : Point) (ω : Inputs) (u : Vertex) : Prop :=
  Through ((l.route a).site ω) u ∧ 2*a.1 ≤ u.height ∧ u.height ≤ 2*(a.1+f.layers)

theorem layers (l : Label f) : l.frame.layers = f.layers := by
  rcases l with ⟨_,_|_⟩ <;> rfl

theorem next_time (l : Label f) (a : Point) : (l.next a).1 = a.1+f.layers := by
  simp [next,Frame.period,l.layers,add_comm]

theorem next_near (l : Label f) (hd : 0 ≤ f.drift) (a : Point) : l.next a ∈ box f a 1 := by
  have he : |l.frame.drift| = f.drift := by
    rcases l with ⟨_,_|_⟩ <;> simp [frame,Frame.flip,abs_of_nonneg hd]
  simp [next,Frame.period,l.layers,box,he]

theorem next_shift (l : Label f) (a b : Point) : l.next (a+b) = l.next a+b := by
  simp [next,add_assoc]

theorem next_flip (l : Label f) (a : Point) : l.flip.next (mirror a) = mirror (l.next a) := by
  have he : l.flip.frame.period = mirror l.frame.period := by
    rcases l with ⟨_,_|_⟩
    · rfl
    · change f.period = mirror (mirror f.period)
      simp [mirror]
  rw [next,next,he]
  ext <;> simp [mirror,add_comm]

theorem route_next (l : Label f) (a : Point) (ω : Inputs) :
    (l.route (l.next a)).site ω = (l.route a).site ω := by
  funext j
  have hp := l.rule.periodic (shift a ω) (j-((l.frame.layers:ℤ)+a.1))
  rw [shift_shift,show j-((l.frame.layers:ℤ)+a.1)+l.frame.layers = j-a.1 by omega] at hp
  simp only [route,next,Rule.atPoint,Prod.fst_add,Prod.snd_add,hp,add_assoc]
  rfl

theorem vertex_next (l : Label f) (a : Point) (ω : Inputs) :
    l.vertex (l.next a) ω = .site (a.1+f.layers) ((l.route a).site ω (a.1+f.layers)) := by
  rw [vertex,l.next_time,l.route_next]

theorem visits_first (l : Label f) (a : Point) (ω : Inputs) : l.Visits a ω (l.vertex a ω) :=
  ⟨rfl,le_rfl,by simp only [vertex,Vertex.height]; omega⟩

theorem visits_last (l : Label f) (a : Point) (ω : Inputs) : l.Visits a ω (l.vertex (l.next a) ω) := by
  rw [l.vertex_next]
  exact ⟨rfl,by simp only [Vertex.height]; omega,le_rfl⟩

theorem mark_eq (l : Label f) (Λ : ℕ) (a : Point) (ω : Inputs) :
    mark Λ l.rule a ω = correction Λ (l.vertex a ω) ω.1 := rfl

theorem mark_next (l : Label f) (Λ : ℕ) (a : Point) (ω : Inputs) :
    mark Λ l.rule (l.next a) ω = (l.route a).mark Λ (a.1+f.layers) ω := by
  rw [l.mark_eq,l.vertex_next]
  rfl

theorem route_budget (l : Label f) (hΛ : 0 < Λ) (a : Point) :
    (l.route a).budget Λ a.1 f.layers = l.road.mean Λ := by
  have h := l.rule.atPoint_budget a hΛ a.1 1
  rwa [one_mul,l.layers,Nat.cast_one,one_mul,l.mean] at h

theorem control_period (l : Label f) (h : Scale f n m) (a : Point) :
    Controls (box f a 30) (l.route a) a.1 f.layers :=
  (l.control h (mem_box h.drift.le _ _)).short (by omega) (by omega)

end Label

def bill (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (ω : Inputs) :=
  (l.route a).charge Λ a.1 f.layers ω - G Λ r l (l.next a) ω + G Λ r l a ω

theorem bill_eq (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (ω : Inputs) :
    bill Λ r l a ω = (l.route a).defect Λ a.1 f.layers ω +
      (remainder Λ r l (l.next a) ω - remainder Λ r l a ω) := by
  simp only [bill,Route.defect,remainder,Pi.sub_apply,l.mark_next]
  change _ = _ + (_ - ((l.route a).mark Λ a.1 ω - _))
  ring

theorem bill_small (hΛ : 0 < Λ) (h : Scale f n m) (hr : r.mean Λ ≤ β)
    (hl : l.road.mean Λ ≤ β) (a : Point) : Small Λ (bill Λ r l a) (120601*β) := by
  have hd := small_defect hΛ ((l.route_budget hΛ a).le.trans hl)
  have hm := near_marks hΛ h (box_symm (l.next_near h.drift.le a)) hr hl hl
  have he := hd.add hm
  rw [show β+120600*β = 120601*β by ring] at he
  exact he.congr fun ω => (bill_eq _ _ _ _ ω).symm

theorem bill_uses (h : Scale f n m) (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) :
    Uses (box f a 101) (bill Λ r l a) := by
  intro ω η he
  have h₁ := ((l.control_period h a).charge Λ).mono
    (box_mono h.drift.le (by decide : 30 ≤ 101)) ω η he
  have h₂ := G_uses h Λ r l (l.next a) ω η
    (fun _ hp => he _ (box_add (l.next_near h.drift.le a) hp))
  have h₃ := (G_uses h Λ r l a).mono (box_mono h.drift.le (by decide : 100 ≤ 101)) ω η he
  rw [bill,bill,h₁,h₂,h₃]

end
end KPZ.Local
