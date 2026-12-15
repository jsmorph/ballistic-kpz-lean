module

public import KPZ.FreeWindow.Trajectory

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

open Response HeightMoments

variable {P : ℝ → List Move} {l : List Move} {z H : ℝ}

theorem Trajectory.segment (h : Trajectory w a d i P) (ha : a ≤ u) (hd : u ≤ d) :
    Segment (read w a u) i (P u) := by
  obtain ⟨x,hx,hp⟩ := h.portion a u le_rfl ha hd
  rw [hx,h.start,List.nil_append]
  rw [h.start] at hp
  exact hp

theorem Trajectory.initial (h : Trajectory w a d i P) (ha : a ≤ u) (hd : u ≤ d) :
    ∃ r, P d = P u ++ r := by
  obtain ⟨x,hx,_⟩ := h.portion u d ha hd le_rfl
  exact ⟨x,hx⟩

theorem realize (hw : Regular w) (had : a ≤ d) (hp : Segment (read w a d) i l) :
    ∃ P, Trajectory w a d i P ∧ P d = l := by
  classical
  obtain ⟨B,hB,hl⟩ := ((eventually_ge_atTop ({endpoint i l} : Box)).and hp).exists
  have hi := word_inside hl (fun _ hx => Barrier.in_view (BoxBounds.consistent hw had) hx)
    (hB (Finset.mem_singleton_self _))
  have hs (u : ℝ) (ha : a ≤ u) (hd : u ≤ d) :
      ∃ p q, l = p ++ q ∧ Path (read w a u B) i p := by
    rw [read_append hw ha hd] at hl
    obtain ⟨p,q,he,hr,_⟩ := hl.split
    exact ⟨p,q,he,hr⟩
  choose! P Q he hr using hs
  refine ⟨P,⟨?_,?_⟩,?_⟩
  · have h₀ := hr a le_rfl had
    rw [read_same] at h₀
    exact prefix_unique h₀ (.nil _) (a := []) (b := P a) (by simp)
  · intro u v ha huv hd
    have hu := hr u ha (huv.trans hd)
    have hv := hr v (ha.trans huv) hd
    have he' := he v (ha.trans huv) hd
    rw [read_append hw ha huv] at hv
    obtain ⟨p,q,hpq,hp,hq⟩ := hv.split
    rw [hpq,List.append_assoc] at he'
    have hx := prefix_unique hp hu (he'.symm.trans (he u ha (huv.trans hd)))
    subst p
    refine ⟨q,hpq,?_⟩
    rw [he v (ha.trans huv) hd] at hi
    have ht : endpoint (endpoint i (P u)) q ∈ B := by
      rw [← endpoint_append,← hpq]
      exact hi.cut
    have hc := BoxBounds.consistent hw huv
    exact (word_inside hq (fun _ hx => Barrier.in_view hc hx) ht).segment hc hq
  · exact prefix_unique (hr d had le_rfl) hl
      ((he d had le_rfl).symm.trans (List.append_nil l).symm)

theorem Trajectory.constant (h : Trajectory w a d i P) (hw : Regular w)
    (ha : a ≤ u) (huv : u ≤ v) (hd : v ≤ d)
    (he : w v {site i P u} = w u {site i P u}) : P v = P u := by
  obtain ⟨p,hh,hp⟩ := h.portion u v ha huv hd
  have hc := BoxBounds.consistent hw huv
  have h₀ : read w u v {site i P u} = [] := by simp [BoxBounds.read,he]
  have h₁ : Path (read w u v {site i P u}) (site i P u) [] := by rw [h₀];exact .nil _
  have hs : Segment (read w u v) (site i P u) [] :=
    (word_inside h₁ (fun _ hx => Barrier.in_view hc hx) (Finset.mem_singleton_self _)).segment hc h₁
  have hx := segment_prefix_unique hp hs (a := []) (b := p) (by simp)
  rw [hh,hx,List.append_nil]

end
end KPZ.FreeWindow
