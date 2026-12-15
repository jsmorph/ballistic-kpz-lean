module

public import KPZ.FreeWindow.Blocks
public import KPZ.HeightMoments.Words
public import KPZ.ScoreError

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

open Response HeightMoments

variable {P : ℝ → List Move}

/-- P t is the list of decisions taken through time t. -/
structure Trajectory (w : ℝ → Slice) (a d : ℝ) (i : ℤ) (P : ℝ → List Move) : Prop where
  start : P a = []
  portion : ∀ u v, a ≤ u → u ≤ v → v ≤ d →
    ∃ l, P v = P u ++ l ∧ Segment (read w u v) (endpoint i (P u)) l

def site (i : ℤ) (P : ℝ → List Move) (t : ℝ) := endpoint i (P t)
def gain (P : ℝ → List Move) (t : ℝ) := score (P t)

theorem Trajectory.allowed (h : Trajectory w a d i P) : Allowed w a d (site i P) (gain P) := by
  intro u v ha huv hd
  obtain ⟨l,hl,hp⟩ := h.portion u v ha huv hd
  obtain ⟨B,hB⟩ := hp.exists
  unfold site gain
  rw [hl,score_append,endpoint_append,Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _,B,l,hB,rfl,le_rfl⟩

def Confined (b K s : ℝ) (n : ℕ) (w : ℝ → Slice) :=
  ∃ i P, Trajectory w 0 n i P ∧ OnStrip b 0 0 (8*s) 0 n (site i P) ∧
    profile b*n-K*s < gain P n

def chance (b K : ℝ) (s n : ℕ) :=
  process.real {ξ | Confined b K s n (clocksAt ξ)}

def stays (r : History) := r.map (fun _ => Move.stay)

theorem stays_end (r : History) : endpoint 0 (stays r) = 0 := by
  induction r with
  | nil => rfl
  | cons x r ih => exact ih

theorem stays_path (hr : ∀ i ∈ r, i ∈ ({0} : Box)) : Path r 0 (stays r) := by
  induction r with
  | nil => exact .nil _
  | cons x r ih =>
    have hx := Finset.mem_singleton.mp (hr x List.mem_cons_self)
    subst x
    exact .act Move.stay (ih fun i hi => hr i (List.mem_cons_of_mem _ hi))

theorem stationary (hw : Regular w) (d : ℝ) :
    Trajectory w 0 d 0 (fun t => stays (w t {0})) := by
  constructor
  · rw [hw.zero 0 le_rfl];rfl
  intro u v _ huv _
  have hc := BoxBounds.consistent hw huv
  have he : ∀ i ∈ read w u v {0}, i ∈ ({0} : Box) :=
    fun _ hi => Barrier.in_view hc hi
  have hp := stays_path he
  refine ⟨stays (read w u v {0}),?_,?_⟩
  · have h₁ : w v {0} = w u {0} ++ read w u v {0} := by
      obtain ⟨s,h⟩ := hw.prefix huv {0}
      rw [BoxBounds.read,← h,List.drop_left]
    rw [h₁,stays,List.map_append];rfl
  rw [stays_end]
  exact (word_inside hp he (by rw [stays_end];simp)).segment hc hp

end
end KPZ.FreeWindow
