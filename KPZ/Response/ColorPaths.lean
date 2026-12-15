module

public import KPZ.Response.HistoryBK
public import KPZ.Response.Avoidance

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Rings

open Exposure
open scoped Classical

/-- Assign each ring to at most one path, keeping the order within each history. -/
inductive Coloring {J : Type} : History → (J → History) → Prop
  | nil : Coloring [] (fun _ => [])
  | cons {r : History} {v : J → History} (a : ℤ) (S : Set J) (hs : S.Subsingleton)
      (h : Coloring r v) : Coloring (a :: r) (fun i => if i ∈ S then a :: v i else v i)

variable {n : ℕ} {r : History}

theorem Coloring.remove {v : Fin (n+1) → History} (h : Coloring r v) :
    ∃ t, Separate r (v 0) t ∧ Coloring t (fun i : Fin n => v i.succ) := by
  induction h with
  | nil => exact ⟨[],.nil,.nil⟩
  | @cons r v a S hs h ih =>
    obtain ⟨t,ht,hc⟩ := ih
    by_cases hz : 0 ∈ S
    · have he (i : Fin n) : i.succ ∉ S :=
        fun hi => i.succ_ne_zero (hs hi hz)
      simp only [ite_eq_left hz,ite_eq_right (he _)]
      exact ⟨t,.left a ht,hc⟩
    · have he : (Fin.succ ⁻¹' S).Subsingleton :=
        fun _ hi _ hj => Fin.succ_injective _ (hs hi hj)
      exact ⟨a :: t,by simp only [ite_eq_right hz]; exact .right a ht,.cons a _ he hc⟩

theorem Coloring.mem_many {v : Fin n → History} {U : Set History} (h : Coloring r v)
    (hu : ∀ i, v i ∈ U) : r ∈ many U n := by
  induction n generalizing r with
  | zero => trivial
  | succ n ih =>
    obtain ⟨t,ht,hc⟩ := h.remove
    exact ⟨v 0,hu 0,t,ih hc (fun i => hu i.succ),ht⟩

private theorem skip_one {a x : ℤ} {u : List Move} (h : Path [a] x u) (he : a ≠ x) :
    u = [] := by
  cases h with
  | skip _ hp => cases hp; rfl
  | act => exact (he rfl).elim

theorem color_paths {J : Type} {x : J → ℤ} {w : J → List Move}
    (hp : ∀ i, Path r (x i) (w i))
    (hd : Pairwise (fun i j => ¬Meets (x i) (w i) (x j) (w j) r)) :
    ∃ v : J → History, Coloring r v ∧ ∀ i, Path (v i) (x i) (w i) := by
  induction r generalizing x w with
  | nil => exact ⟨_,.nil,hp⟩
  | cons a r ih =>
    choose u z he hu hz using fun i =>
      (show Path ([a] ++ r) (x i) (w i) from hp i).split
    let S := {i | a = x i}
    have hs : S.Subsingleton := by
      intro i hi j hj
      by_contra hn
      apply hd hn
      have he : x i = x j := Eq.trans (Eq.symm hi) hj
      rw [he]
      exact Meets.start (he ▸ hp i) (hp j)
    have ht : Pairwise (fun i j =>
        ¬Meets (endpoint (x i) (u i)) (z i) (endpoint (x j) (u j)) (z j) r) := by
      intro i j hn hm
      apply hd hn
      rw [he i,he j]
      exact Meets.prepend (hu i) (hu j) hm
    obtain ⟨v,hv,hv'⟩ := ih hz ht
    refine ⟨_,.cons a S hs hv,fun i => ?_⟩
    rw [he i]
    split
    · exact (hu i).append (hv' i)
    next hi =>
      have hz' := skip_one (hu i) hi
      rw [hz',List.nil_append]
      simpa [hz',endpoint] using hv' i

def separated (R : ℤ → ℤ → ℕ → Prop) (k : ℕ) : Set History :=
  {r | ∃ (x : Fin k → ℤ) (w : Fin k → List Move),
    (∀ i, Path r (x i) (w i) ∧ R (x i) (endpoint (x i) (w i)) (score (w i))) ∧
    Pairwise (fun i j => ¬Meets (x i) (w i) (x j) (w j) r)}

variable {R : ℤ → ℤ → ℕ → Prop}

theorem separated_many (R : ℤ → ℤ → ℕ → Prop) (k : ℕ) :
    separated R k ⊆ many (possible R) k := by
  rintro r ⟨x,w,h,hd⟩
  obtain ⟨v,hv,hp⟩ := color_paths (fun i => (h i).1) hd
  exact hv.mem_many fun i => ⟨x i,w i,hp i,(h i).2⟩

theorem closed_possible (hr : ∀ x y, Monotone (R x y)) :
    ClosedUnderInsertion (possible R) := by
  rintro _ _ h ⟨x,w,hw,he⟩
  obtain ⟨q,hq,h₁,h₂,_⟩ := hw.insert h
  exact ⟨x,q,hq,h₁.symm ▸ hr x _ h₂ he⟩

/-- The fixed-box disjoint path estimate used in (cl-disjoint). -/
theorem separated_bound (hr : ∀ x y, Monotone (R x y)) (B : Box) (t : ℝ≥0) (k : ℕ) :
    (historyLaw B t).real (separated R k) ≤ (historyLaw B t).real (possible R) ^ k :=
  (measureReal_mono (separated_many R k)).trans (history_many (closed_possible hr) B t k)

def onLine (U : Set History) : Set Slice := {ω | ∃ B, ω B ∈ U}

theorem onLine_measurable (U : Set History) : MeasurableSet (onLine U) := by
  simp only [onLine,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun B => (measurable_pi_apply B) MeasurableSet.of_discrete

theorem separated_line (hr : ∀ x y, Monotone (R x y)) (t : ℝ≥0) (k : ℕ) :
    (clocks t).real (onLine (separated R k)) ≤
      (clocks t).real (onLine (possible R)) ^ k := by
  let F := fun B : Box => {ω : Slice | Consistent ω ∧ ω B ∈ many (possible R) k}
  have hm : Monotone F := by
    intro B C h ω he
    refine ⟨he.1,many_closed _ _ ?_ he.2⟩
    rw [← he.1 B C h]
    exact restrict_sublist _ _
  have hs : onLine (separated R k) ≤ᵐ[clocks t] ⋃ B, F B := by
    filter_upwards [clocks_consistent t] with ω h he
    obtain ⟨B,hB⟩ := he
    exact Set.mem_iUnion.mpr ⟨B,h,separated_many _ _ hB⟩
  rw [Measure.real,Measure.real,← ENNReal.toReal_pow,
    ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.pow_ne_top (measure_ne_top _ _))]
  apply le_trans (measure_mono_ae hs)
  rw [hm.measure_iUnion]
  refine iSup_le fun B => ?_
  have h₁ : clocks t (F B) ≤ historyLaw B t (many (possible R) k) := by
    rw [← (clocks_in t B).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    exact measure_mono fun _ h => h.2
  have h₂ : historyLaw B t (possible R) ≤ clocks t (onLine (possible R)) := by
    rw [← (clocks_in t B).measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
    exact measure_mono fun _ h => ⟨B,h⟩
  refine h₁.trans (le_trans ?_ (pow_le_pow_left' h₂ k))
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.pow_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_pow]
  exact history_many (closed_possible hr) B t k

end Rings

end Coordinates

end Response

end
end KPZ
