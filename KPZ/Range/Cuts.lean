module

public import KPZ.Range.Basic
public import KPZ.Witness.Refine

@[expose] public section

namespace KPZ.Range

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals
open Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {s : ℝ≥0} {C p r D A U H G R q v d t : ℝ} {i j o : ℤ} {S : Set ℝ}
  {ω : Slice} {ρ : Timeline} {B : Box} {m k : ℕ} {w : List Move}

def cut (s : ℝ≥0) (m i : ℕ) : ℝ := i*(s/m:ℝ)

def cuts (s : ℝ≥0) := Set.range (fun p : ℕ × ℕ => cut s p.1 p.2)

theorem cut_mem (s : ℝ≥0) (m i : ℕ) : cut s m i ∈ cuts s := ⟨(m,i),rfl⟩

theorem cuts_countable (s : ℝ≥0) : (cuts s).Countable := Set.countable_range _

theorem start_mem (s : ℝ≥0) : 0 ∈ cuts s := ⟨(1,0),by simp [cut]⟩

theorem finish_mem (s : ℝ≥0) : (s:ℝ) ∈ cuts s := ⟨(1,1),by simp [cut]⟩

theorem cut_last (s : ℝ≥0) (hm : 0 < m) : cut s m m = s := by
  unfold cut
  field_simp

theorem cut_nonneg (s : ℝ≥0) (m i : ℕ) : 0 ≤ cut s m i := by unfold cut; positivity

theorem cut_mono (s : ℝ≥0) (m : ℕ) : Monotone (cut s m) := by
  intro i j h
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem cut_duration (s : ℝ≥0) (m i : ℕ) :
    duration (cut s m i) (cut s m (i+1)) = s/m := by
  apply NNReal.eq
  rw [span (cut_mono s m i.le_succ)]
  unfold cut
  push_cast
  ring

def Isolated (s : ℝ≥0) (m : ℕ) (B : Box) (ρ : Timeline) :=
  ∀ j : Fin m, (ρ (cut s m j,cut s m (j.val+1)) B).length ≤ 1

theorem bad_cut (s : ℝ≥0) (B : Box) (hm : 0 < m) :
    process.real {ρ | ¬Isolated s m B ρ} ≤ (B.card*s:ℝ)^2/m := by
  let E := fun j : Fin m => {ρ : Timeline | ¬(ρ (cut s m j,cut s m (j.val+1)) B).length ≤ 1}
  have hh (j : Fin m) : process.real (E j) ≤ (B.card*(s/m:ℝ))^2 := by
    have hp := clock_law (cut s m j) (cut s m (j.val+1))
    rw [cut_duration] at hp
    have h := ((Witness.length_law B (s/m)).comp (clocks_in _ B)).comp hp
    have he := h.measureReal_preimage (s := {k | ¬ k ≤ 1})
      MeasurableSet.of_discrete.nullMeasurableSet
    exact he.le.trans (by simpa using Witness.poisson_multiple (B.card*(s/m)))
  apply le_trans _ ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum (fun i _ => hh i)).trans ?_))
  · refine measureReal_mono ?_
    exact fun _ h => Set.mem_iUnion.mpr (not_forall.mp h)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  exact le_of_eq (by field_simp)

theorem isolated (s : ℝ≥0) : ∀ᵐ ρ ∂process, ∀ B : Box, ∃ m : ℕ, 0 < m ∧ Isolated s m B ρ := by
  apply ae_all_iff.mpr
  intro B
  rw [ae_iff,← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto (tendsto_natCast_atTop_atTop.const_div_atTop ((B.card*s:ℝ)^2))
  filter_upwards [eventually_gt_atTop 0] with m hm
  refine le_trans (measureReal_mono ?_) (bad_cut s B hm)
  exact fun ρ h hi => h ⟨m,hm,hi⟩

structure Regular (s : ℝ≥0) (ρ : Timeline) : Prop where
  start : ρ (0,0) = empty
  finish : ρ (s,s) = empty
  separate : ∀ B : Box, ∃ m : ℕ, 0 < m ∧ Isolated s m B ρ
  step : ∀ a ∈ cuts s, ∀ b ∈ cuts s, 0 ≤ a → a ≤ b →
    ρ (0,b) = KPZ.join (ρ (0,a),ρ (a,b))
  depth : ∀ a ∈ cuts s, ∀ b ∈ cuts s, ∀ x, FiniteDepth (ρ (a,b)) x

theorem regular (s : ℝ≥0) : ∀ᵐ ρ ∂process, Regular s ρ := by
  have hc := cuts_countable s
  have h₁ : ∀ᵐ ρ ∂process, ∀ a ∈ cuts s, ∀ b ∈ cuts s, 0 ≤ a → a ≤ b →
      ρ (0,b) = KPZ.join (ρ (0,a),ρ (a,b)) := by
    refine (ae_ball_iff hc).mpr fun a _ => (ae_ball_iff hc).mpr fun b _ => ?_
    exact ae_all_iff.mpr fun ha => ae_all_iff.mpr (concat ha)
  have h₂ : ∀ᵐ ρ ∂process, ∀ a ∈ cuts s, ∀ b ∈ cuts s, ∀ x, FiniteDepth (ρ (a,b)) x := by
    refine (ae_ball_iff hc).mpr fun a _ => (ae_ball_iff hc).mpr fun b _ => ?_
    exact (clock_law a b).quasiMeasurePreserving.ae (finite_depth _)
  filter_upwards [inactive (le_refl 0),inactive (le_refl (s:ℝ)),isolated s,h₁,h₂]
    with ρ hs hf hi he hd
  exact ⟨hs,hf,hi,he,hd⟩

theorem discrete_intermediate {f : ℕ → ℕ} (h₀ : f 0 = 0)
    (h : ∀ j < m, f (j+1) ≤ f j+1) (hk : k ≤ f m) : ∃ j ≤ m, f j = k := by
  induction m with
  | zero => exact ⟨0,le_rfl,by omega⟩
  | succ m ih =>
    by_cases he : k ≤ f m
    · obtain ⟨j,hj,hf⟩ := ih (fun i hi => h i (hi.trans m.lt_succ_self)) he
      exact ⟨j,hj.trans m.le_succ,hf⟩
    · have hm := h m m.lt_succ_self
      exact ⟨m+1,le_rfl,by omega⟩

theorem Regular.split (h : Regular s ρ) {u v : History} (hp : ρ (0,s) B = u ++ v) :
    ∃ a ∈ cuts s, 0 ≤ a ∧ a ≤ s ∧ ρ (0,a) B = u ∧ ρ (a,s) B = v := by
  obtain ⟨m,hm,hi⟩ := h.separate B
  let f := fun j => (ρ (0,cut s m j) B).length
  have h₀ : f 0 = 0 := by simp [f,cut,h.start,empty]
  have h₁ (j : ℕ) (hj : j < m) : f (j+1) ≤ f j+1 := by
    unfold f
    rw [h.step _ (cut_mem s m j) _ (cut_mem s m (j+1)) (cut_nonneg _ _ _)
      (cut_mono s m j.le_succ),KPZ.join,List.length_append]
    exact Nat.add_le_add_left (hi ⟨j,hj⟩) _
  have h₂ : u.length ≤ f m := by simp [f,cut_last _ hm,hp]
  obtain ⟨j,hj,he⟩ := discrete_intermediate h₀ h₁ h₂
  have h₃ := cut_mem s m j
  have h₄ := cut_nonneg s m j
  have h₅ : cut s m j ≤ s := (cut_mono s m hj).trans_eq (cut_last s hm)
  refine ⟨_,h₃,h₄,h₅,List.append_inj ?_ he⟩
  rwa [h.step _ h₃ _ (finish_mem s) h₄ h₅] at hp

end
end KPZ.Range
