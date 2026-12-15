module

public import KPZ.MarkedRows.First
public import KPZ.MarkedRows.Selected
public import KPZ.Centered.Failure

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered

variable {n : ℕ} {s : ℝ≥0} {ω : Sample n} {x : ℕ → ℤ} {R : Fin n → ℝ}

private abbrev Data (n : ℕ) := Box × (Fin n → History) × ℕ

private def Fits (s : ℝ≥0) (a : Data n) (P : Track) :=
  Trip a.1 a.2.1 P ∧ P.site 0 = 0 ∧ P.site n = 0 ∧
    adjusted P s 0 n ≤ speed*((n:ℝ≥0)*s:ℝ≥0) - a.2.2

private def Matches (s : ℝ≥0) (a : Data n) (ω : Sample n) :=
  (∃ P, Fits s a P) ∧ (fun i => ω i a.1) = a.2.1 ∧ passageScore 0 0 (slab 0 n ω) = ↑a.2.2

private theorem matches_measurable (s : ℝ≥0) (a : Data n) :
    MeasurableSet {ω | Matches s a ω} :=
  (MeasurableSet.const _).inter <|
    ((grid_boxes s (fun _ : Fin n => a.1)).measurable (measurableSet_singleton a.2.1)).inter
      ((first_measure s (le_refl n)).measurable (passageScore_measurable 0 0 a.2.2))

private theorem matches_exist (s : ℝ≥0) (n : ℕ) :
    ∀ᵐ ω ∂grid s n, ∃ a : Data n, Matches s a ω := by
  filter_upwards [coherent_ae s n,(first_measure s (le_refl n)).quasiMeasurePreserving.ae
    (finite_depth (n*s))] with ω hc hd
  have hz := (Reversal.score_threshold (y := 0) (k := 0) (hd 0)).mpr ⟨∅,Leg.wait _ _⟩
  obtain ⟨k,hk,_⟩ := Intervals.score_above hz
  have hr : passageScore 0 0 (slab 0 n ω) ≠ ⊥ := hk ▸ WithBot.coe_ne_bot
  obtain ⟨D,P,hp,hx,hy,hq⟩ := maximizing_track hc hr (rfl : n*s = n*s)
  rw [Q0,score0_eq hk] at hq
  exact ⟨(D,(fun i => ω i D),k),⟨P,hp,hx,hy,hq⟩,rfl,hk⟩

theorem starts (s : ℝ≥0) (n : ℕ) :
    ∃ x : Sample n → ℕ → ℤ, Measurable x ∧
      ∀ᵐ ω ∂grid s n, ∃ P : Track, Optimal n s (n*s) 0 ω P ∧ ∀ j ≤ n, P.site j = x ω j := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat (Data n)
  have hp (j) : ∃ P, (∃ T, Fits s (e j) T) → Fits s (e j) P := by
    by_cases h : ∃ T, Fits s (e j) T
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨⟨fun _ => 0,fun _ => 0⟩,fun hw => (h hw).elim⟩
  choose P hP using hp
  obtain ⟨I,hI,h⟩ := select_first (fun j => Matches s (e j)) (fun j => matches_measurable _ _)
  refine ⟨fun ω => (P (I ω)).site,(measurable_of_countable (fun i => (P i).site)).comp hI,?_⟩
  filter_upwards [matches_exist s n] with ω ⟨a,ha⟩
  obtain ⟨j,rfl⟩ := he a
  obtain ⟨hf,hw,hk⟩ := (h ω j ha).2
  obtain ⟨ht,hx,hy,hq⟩ := hP (I ω) hf
  refine ⟨P (I ω),⟨⟨(e (I ω)).1,by rwa [hw]⟩,hx,hy,?_⟩,fun _ _ => rfl⟩
  rw [Q0,score0_eq hk]
  exact hq


theorem step_costs {P : Track} (h : Optimal n s (n*s) 0 ω P)
    (hx : ∀ j ≤ n, P.site j = x j) (hd : ∀ i y, FiniteDepth (ω i) y) :
    (∀ i : Fin n, passageScore (x i.val) (x (i.val+1)) (ω i) ≠ ⊥) ∧
    (∑ i : Fin n, Q0 s (x i.val) (x (i.val+1)) (ω i)) ≤ Q0 (n*s) 0 0 (slab 0 n ω) := by
  obtain ⟨D,hD⟩ := h.trip
  have hi (i : Fin n) := adjusted_step hD s i (hd i _)
  have he (i : Fin n) : passageScore (x i.val) (x (i.val+1)) (ω i) ≠ ⊥ ∧
      Q0 s (x i.val) (x (i.val+1)) (ω i) ≤ adjusted P s i.val (i.val+1) := by
    rw [← hx _ i.isLt.le,← hx _ i.isLt]
    exact hi i
  exact ⟨fun i => (he i).1,(Finset.sum_le_sum fun i _ => (he i).2).trans
    ((adjusted_sum _ _ _).trans_le h.value)⟩

end
end KPZ.MarkedRows
