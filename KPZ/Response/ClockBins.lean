module

public import KPZ.Intervals.Independent
public import KPZ.Witness.Refine
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

abbrev Tile := ℤ × ℤ
abbrev Row (n : ℕ) := Fin (2^n) → ℕ
abbrev Counts := (n : ℕ) → Row n
abbrev Input := Tile → Counts

def step (n : ℕ) : ℝ := ((2:ℝ)^n)⁻¹
def date (m : ℤ) (n j : ℕ) : ℝ := m + (j:ℝ)*step n

def bin (m : ℤ) (n : ℕ) (j : Fin (2^n)) : Interval :=
  (date m n j,date m n (j.val+1))

def observe (ξ : Timeline) (i : Tile) (n : ℕ) (j : Fin (2^n)) : ℕ :=
  (ξ (bin i.1 n j) {i.2}).length

@[fun_prop] theorem measurable_observe : Measurable observe :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    Measurable.of_discrete.comp ((measurable_pi_apply _).comp (measurable_pi_apply _))

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

@[simp] theorem date_start (m : ℤ) (n : ℕ) : date m n 0 = m := by simp [date]

@[simp] theorem date_end (m : ℤ) (n : ℕ) : date m n (2^n) = m+1 := by
  simp [date,step]

theorem date_mono (m : ℤ) (n : ℕ) : StrictMono (date m n) := by
  intro i j h
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (step_pos _)) _

theorem date_step (m : ℤ) (n j : ℕ) :
    date m n (j+1) = date m n j + step n := by
  rw [date,date,Nat.cast_add,Nat.cast_one]
  ring

theorem bins_positive (n : ℕ) (p : ℤ × Fin (2^n)) :
    (bin p.1 n p.2).1 < (bin p.1 n p.2).2 :=
  date_mono _ _ (Nat.lt_succ_self _)

theorem bins_separate (n : ℕ) :
    Intervals.Separated (fun p : ℤ × Fin (2^n) => bin p.1 n p.2) := by
  have hs (i j : ℤ) (a b : Fin (2^n)) (h : i < j) :
      (bin i n a).2 ≤ (bin j n b).1 := by
    have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    have ha := (date_mono i n).monotone (show a.val+1 ≤ 2^n from a.isLt)
    have hb := (date_mono j n).monotone (Nat.zero_le b.val)
    rw [date_end] at ha
    rw [date_start] at hb
    exact ha.trans (h'.trans hb)
  rintro ⟨i,a⟩ ⟨j,b⟩ hn
  rcases lt_trichotomy i j with h|rfl|h
  · exact Or.inl (hs i j a b h)
  · rcases lt_or_gt_of_ne (show a ≠ b by rintro rfl; contradiction) with h|h
    · exact Or.inl ((date_mono _ _).monotone h)
    · exact Or.inr ((date_mono _ _).monotone h)
  · exact Or.inr (hs j i b a h)

def rate (n : ℕ) := (step n).toNNReal

theorem bin_law (n : ℕ) (p : ℤ × Fin (2^n)) :
    MeasurePreserving (fun ξ : Timeline => ξ (bin p.1 n p.2)) process (clocks (rate n)) := by
  simpa [duration,date_step,rate,bin] using clock_law (date p.1 n p.2) (date p.1 n (p.2.val+1))

theorem count_law (n : ℕ) (p : ℤ × Fin (2^n)) (x : ℤ) :
    MeasurePreserving (fun ξ : Timeline => (ξ (bin p.1 n p.2) {x}).length)
      process (poissonMeasure (rate n)) := by
  simpa [Function.comp_def] using ((Witness.length_law {x} (rate n)).comp
    (clocks_in (rate n) {x})).comp (bin_law n p)

private theorem counts_independent (n : ℕ) :
    iIndepFun (fun p : (ℤ × Fin (2^n)) × ℤ =>
      fun ξ : Timeline => (ξ (bin p.1.1 n p.1.2) {p.2}).length) process := by
  let F := fun (x : ℤ) (ω : Slice) => (ω {x}).length
  have hm (x : ℤ) : Measurable (F x) :=
    Measurable.of_discrete.comp (measurable_pi_apply _)
  have hi := independent (q := fun p : ℤ × Fin (2^n) => bin p.1 n p.2)
    (bins_positive n) (bins_separate n)
  apply iIndepFun_uncurry' (X := fun (p : ℤ × Fin (2^n)) x (ξ : Timeline) => F x (ξ (bin p.1 n p.2)))
    (fun p x => (hm x).comp (bin_law n p).measurable)
    (hi.comp (fun _ ω x => F x ω) (fun _ => Measurable.of_eval fun x => hm x))
  intro p
  have hf : iIndepFun F (clocks (rate n)) :=
    (clocks_iIndep (fun x : ℤ => {x}) (fun _ _ h => Finset.disjoint_singleton.mpr h)
      (rate n)).comp (fun _ => List.length) fun _ => Measurable.of_discrete
  let g := fun ξ : Timeline => ξ (bin p.1 n p.2)
  have hg : MeasurePreserving g process (clocks (rate n)) := bin_law n p
  change iIndepFun (fun x => F x ∘ g) process
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (hm i).comp hg.measurable)]
  have he := hf.map_fun_eq_infinitePi_map (fun x => hm x)
  rw [← hg.map_eq] at he
  have hh : Measurable (fun ω i => F i ω) := Measurable.of_eval fun x => hm x
  simp only [Measure.map_map hh hg.measurable,Measure.map_map (hm _) hg.measurable] at he
  exact he

def level (n : ℕ) (y : Input) (i : Tile) := y i n

@[fun_prop] theorem measurable_level (n : ℕ) : Measurable (level n) := by
  unfold level
  fun_prop

def rowLaw (n : ℕ) : Measure (Row n) :=
  Measure.infinitePi (fun _ => poissonMeasure (rate n))

instance (n : ℕ) : IsProbabilityMeasure (rowLaw n) := by unfold rowLaw; infer_instance

theorem level_law (n : ℕ) :
    MeasurePreserving (level n ∘ observe) process (Measure.infinitePi fun _ => rowLaw n) := by
  let e : Tile × Fin (2^n) → (ℤ × Fin (2^n)) × ℤ := fun p => ((p.1.1,p.2),p.1.2)
  have he : Function.Injective e := by
    rintro ⟨⟨i,x⟩,a⟩ ⟨⟨j,y⟩,b⟩ h
    simp [e] at h
    simp [h.1.1,h.1.2,h.2]
  let f := fun (p : Tile × Fin (2^n)) ξ => observe ξ p.1 n p.2
  have hf (p) : MeasurePreserving (f p) process (poissonMeasure (rate n)) :=
    count_law n (e p).1 (e p).2
  have hi : iIndepFun f process := (counts_independent n).precomp he
  have h : MeasurePreserving (fun ξ p => f p ξ) process
      (Measure.infinitePi (fun _ => poissonMeasure (rate n))) := by
    refine ⟨Measurable.of_eval fun i => (hf i).measurable,?_⟩
    rw [hi.map_fun_eq_infinitePi_map (fun i => (hf i).measurable)]
    exact congrArg Measure.infinitePi (funext fun i => (hf i).map_eq)
  have hk : MeasurePreserving (MeasurableEquiv.curry Tile (Fin (2^n)) ℕ)
      (Measure.infinitePi (fun _ => poissonMeasure (rate n))) (Measure.infinitePi fun _ => rowLaw n) :=
    ⟨(MeasurableEquiv.curry ..).measurable,Measure.infinitePi_map_curry (fun _ _ => poissonMeasure (rate n))⟩
  exact hk.comp h

end Coordinates

end Response

end
end KPZ
