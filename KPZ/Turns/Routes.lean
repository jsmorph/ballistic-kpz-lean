module

public import KPZ.Turns.Linear
public import KPZ.Independence

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

namespace Strip

variable (R : Strip) {r : History} {x y : ℤ} {k : ℕ}

def sign : Bool → (ℤ ≃ ℤ)
  | false => Equiv.refl _
  | true => Equiv.neg _

def face : Bool → (ℤ ≃ ℤ)
  | false => Equiv.addRight (1-R.a)
  | true => (Equiv.neg _).trans (Equiv.addRight (1+R.b))

def route (b s : Bool) := (R.face b).trans (sign s)

def observe (b s : Bool) (ω : Slice) : History :=
  relabel (R.route b s) ω R.box

theorem route_neg (h : Leg r x y k) :
    Leg (r.map (Equiv.neg ℤ)) (-x) (-y) k := by
  obtain ⟨w,hw,rfl,hk⟩ := h
  exact ⟨_,hw.flip,endpoint_flip _ _,by rw [score_flip]; exact hk⟩

theorem route_leg (b s : Bool) (h : Leg r x y k) :
    Leg (r.map (R.route b s)) (R.route b s x) (R.route b s y) k := by
  have he : Leg (r.map (R.face b)) (R.face b x) (R.face b y) k := by
    cases b
    · exact h.shift _
    simpa [face,List.map_map,add_assoc] using (route_neg h).shift (1+R.b)
  cases s
  · exact he
  simpa [route,sign,List.map_map] using route_neg he

theorem realize (b s : Bool) (ω : Slice)
    (h : Leg (R.observe b s ω) x y k) :
    Leg (ω (boxes (R.route b s) R.box)) (R.route b s x) (R.route b s y) k := by
  simpa [observe,relabel] using R.route_leg b s h

theorem span (b : Bool) (hx : x ∈ R.box) : 0 < R.face b x := by
  have h := Finset.mem_Icc.mp hx
  cases b <;> simp [face] <;> omega

theorem apart (b : Bool) :
    Disjoint (boxes (R.route b false) R.box) (boxes (R.route b true) R.box) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨u,hu,h₁⟩ := Finset.mem_map.mp hx
  obtain ⟨v,hv,h₂⟩ := Finset.mem_map.mp hy
  have h₃ := R.span b hu
  have h₄ := R.span b hv
  change R.face b u = x at h₁
  change -(R.face b v) = x at h₂
  omega

def runs (s : Bool) := Prod.map (R.observe false s) (R.observe true s)

def pairLaw (n : ℕ) := (historyLaw R.box n).prod (historyLaw R.box n)

instance pairLaw_probability (n : ℕ) : IsProbabilityMeasure (R.pairLaw n) := by
  unfold pairLaw
  infer_instance

theorem observe_pair (n : ℕ) (b : Bool) :
    MeasurePreserving (fun ω => (R.observe b false ω,R.observe b true ω))
      (clocks n) (R.pairLaw n) := by
  exact ((relabel_historyLaw (R.route b false) R.box n).prod
    (relabel_historyLaw (R.route b true) R.box n)).comp (split_clocks (R.apart b) _)

def x₀ (s : Bool) (q : History × History) := R.route false s (R.start q.1)
def x₁ (s : Bool) (q : History × History) := R.route false s (R.stop q.1)
def x₂ (s : Bool) (q : History × History) := R.route true s (R.start q.2)
def x₃ (s : Bool) (q : History × History) := R.route true s (R.stop q.2)

theorem gap_lengths (s : Bool) (q : History × History) :
    |R.x₀ s q| ≤ 2*R.w ∧ |R.x₂ s q-R.x₁ s q| ≤ 2*R.w ∧ |R.x₃ s q| ≤ 2*R.w := by
  have h₁ := R.start_mem q.1
  have h₂ := R.stop_mem q.1
  have h₃ := R.start_mem q.2
  have h₄ := R.stop_mem q.2
  have hw := R.hw
  simp only [Set.mem_Icc] at h₁ h₂ h₃ h₄
  cases s <;> simp [x₀,x₁,x₂,x₃,route,face,sign,abs_eq_max_neg] <;> omega

end Strip

end
end KPZ.Turns
