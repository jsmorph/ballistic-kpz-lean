module

public import KPZ.Barrier.Continuous.Lift
public import KPZ.ClockPath.Right

@[expose] public section

namespace KPZ.BoxBounds

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open ClockPath Intervals HeightMoments Barrier Barrier.RealTime
noncomputable section

variable {n : ℕ} {a b c s u v : ℝ} {x y : ℤ} {w : ℝ → Slice} {B : Box}


def read (w : ℝ → Slice) (a b : ℝ) (B : Box) : History :=
  (w b B).drop (w a B).length

def timeline (w : ℝ → Slice) (s : ℝ) : Timeline :=
  fun p => read w (s+p.1) (s+p.2)

def blocks (w : ℝ → Slice) (s : ℝ) (n : ℕ) : Sample n :=
  rows n 1 (timeline w s)

def clocksAt (ξ : Timeline) (a : ℝ) := history a ξ

def Z (w : ℝ → Slice) (a b : ℝ) (x y : ℤ) :=
  clipped (b-a).toNNReal {x} {y} (timeline w a)

def Reach (w : ℝ → Slice) (a b : ℝ) (x y : ℤ) :=
  ∃ D, Leg (read w a b D) x y 0

theorem read_same (w : ℝ → Slice) (a : ℝ) : read w a a = empty := by
  funext B
  simp [read,empty]

theorem read_append (hw : Regular w) (hab : a ≤ b) (hbc : b ≤ c) (D : Box) :
    read w a c D = read w a b D ++ read w b c D := by
  obtain ⟨p,hp⟩ := hw.prefix hbc D
  rw [read,read,read,← hp,List.drop_left,
    List.drop_append_of_le_length (hw.prefix hab D).length_le]

theorem read_sublist (hw : Regular w) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (D : Box) :
    (read w u v D).Sublist (read w a b D) := by
  rw [read_append hw (hau.trans huv) hvb,read_append hw hau huv]
  exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)

theorem consistent (hw : Regular w) (hab : a ≤ b) : Consistent (read w a b) := by
  intro A B hAB
  have h (D : Box) : w b D = w a D ++ read w a b D := by
    obtain ⟨p,hp⟩ := hw.prefix hab D
    rw [read,← hp,List.drop_left]
  have he := hw.consistent b A B hAB
  rw [h A,h B,restrict,List.filter_append] at he
  rw [← hw.consistent a A B hAB] at he
  exact List.append_cancel_left he

theorem good_timeline (hw : Regular w) (s : ℝ) (t τ : ℝ≥0) : Good t τ (timeline w s) := by
  refine ⟨read_same _ _,?_⟩
  intro a ha b hb hab
  have ha' : 0 ≤ a := by
    rcases ha with ha|⟨i,rfl⟩
    · exact (cuts_sub _ ha).1
    positivity
  funext D
  exact read_append hw (add_le_add_right ha' s) (add_le_add_right hab s) D

theorem read_ae (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ᵐ ξ ∂process, read (clocksAt ξ) a b = ξ (a,b) := by
  filter_upwards [exact_history a,exact_history b,Intervals.concat ha hab] with ξ h₁ h₂ he
  funext D
  simp [read,clocksAt,h₁,h₂,he,join]

@[fun_prop] theorem read_measurable (a b : ℝ) :
    Measurable (fun ξ => read (clocksAt ξ) a b) := by
  refine Measurable.of_eval fun D => ?_
  exact (Measurable.of_discrete (f := fun p : History × History =>
    p.2.drop p.1.length)).comp (((measurable_pi_apply D).comp (measurable_history a)).prodMk
      ((measurable_pi_apply D).comp (measurable_history b)))

theorem read_law (ha : 0 ≤ a) (hab : a ≤ b) :
    MeasurePreserving (fun ξ => read (clocksAt ξ) a b) process (clocks (b-a).toNNReal) :=
  (clock_law a b).congr (read_measurable _ _) ((read_ae ha hab).mono fun _ h => h.symm)

theorem blocks_law (hs : 0 ≤ s) (n : ℕ) :
    MeasurePreserving (fun ξ => blocks (clocksAt ξ) s n) process (grid 1 n) := by
  have h : StrictMono (fun i : Fin (n+1) => s+(i.val:ℝ)) :=
    fun _ _ hij => add_lt_add_right (Nat.cast_lt.mpr hij) _
  have hh := partition_law h
  simp only [Fin.val_castSucc,Fin.val_succ,duration,Nat.cast_add,Nat.cast_one,
    add_sub_add_left_eq_sub,add_sub_cancel_left,Real.toNNReal_one] at hh
  apply hh.congr
  · apply Measurable.of_eval
    intro i
    exact read_measurable _ _
  have he (i : Fin n) := read_ae (by positivity : 0 ≤ s + (i.val:ℝ))
    (by linarith : s + (i.val:ℝ) ≤ s + (i.val+1:ℝ))
  filter_upwards [ae_all_iff.mpr he] with ξ hξ
  funext i
  simpa only [blocks,rows,timeline,NNReal.coe_one,mul_one,Nat.cast_succ] using (hξ i).symm

end

end KPZ.BoxBounds
