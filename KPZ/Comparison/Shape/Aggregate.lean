module

public import KPZ.Comparison.Shape.Block

@[expose] public section

namespace KPZ.Comparison.Shape

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint

variable {q r z x y p v w b α ε η δ D M A H C R K L U E : ℝ} {t h T : ℝ≥0}
  {i j k : ℤ} {ω : Slice} {ρ : Timeline}

def factor := ∑' i, cellWeightTail i

theorem factor_one : 1 ≤ factor := by
  have h := cellWeightTail_summable.le_tsum 0 (fun i _ => cellWeightTail_nonneg i)
  simpa [factor,cellWeightTail] using h

theorem aggregate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hC : 0 ≤ C) (P : ℤ → ℝ → Ω → Prop) (hr : 1 ≤ r)
    (h : ∀ i u, 1 ≤ u → Except μ (C*exp (-u)) (P i u)) :
    Except μ (C*factor*exp (-r)) (fun ω => ∀ i, P i (cellParameter r i) ω) := by
  let F (i : ℤ) := {ω | ¬P i (cellParameter r i) ω}
  have h₁ (i : ℤ) : μ (F i) ≤ ENNReal.ofReal (C*exp (-r)*cellWeightTail i) := by
    have he : μ.real (F i) ≤ C*exp (-r)*cellWeightTail i := by
      rw [mul_assoc,← cellParameter_exp]
      exact h i _ (hr.trans (cellParameter_ge _ _))
    have hh := ENNReal.ofReal_le_ofReal he
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  have h₂ : μ (⋃ i, F i) ≤ ENNReal.ofReal (C*factor*exp (-r)) := by
    apply (measure_iUnion_le F).trans
    apply (tsum_le_tsum (g := fun i => ENNReal.ofReal (C*exp (-r)*cellWeightTail i)) h₁).trans_eq
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (by positivity)
      (cellWeightTail_nonneg i)) (cellWeightTail_summable.mul_left _),tsum_mul_left,mul_right_comm]
    rfl
  have h₃ := ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂
  have hf := zero_lt_one.trans_le factor_one
  rw [ENNReal.toReal_ofReal (by positivity)] at h₃
  apply le_trans _ h₃
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hn
  by_contra he
  apply hn
  exact fun i => by_contra fun hh => he (Set.mem_iUnion.mpr ⟨i,hh⟩)

def tick (k : ℕ) : ℝ≥0 := 2^k

def atGrid (k : ℕ) (i : ℤ) := (i:ℝ)*tick k

def gridWidth (k : ℕ) (m : ℤ) := (m.toNat:ℝ≥0)*tick k

theorem tick_one (k : ℕ) : 1 ≤ tick k := one_le_pow₀ (by norm_num : (1:ℝ≥0) ≤ 2)

theorem tick_pos (k : ℕ) : 0 < tick k := zero_lt_one.trans_le (tick_one _)

theorem tick_real (k : ℕ) : (tick k : ℝ) = 2^k := by simp [tick]

theorem width_le {m : ℤ} (hm : 1 ≤ m) (k : ℕ) : tick k ≤ gridWidth k m := by
  apply le_mul_of_one_le_left (show 0 ≤ tick k from bot_le)
  exact_mod_cast (show 1 ≤ m.toNat by omega)

theorem width_real {m : ℤ} (hm : 1 ≤ m) (k : ℕ) : (gridWidth k m : ℝ) = m*tick k := by
  have h : (m.toNat:ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m)
  rw [gridWidth,NNReal.coe_mul,NNReal.coe_natCast,h]

theorem grid_add {m : ℤ} (hm : 1 ≤ m) (k : ℕ) (j : ℤ) :
    atGrid k j + gridWidth k m = atGrid k (j+m) := by
  rw [atGrid,atGrid,width_real hm,Int.cast_add,add_mul]

theorem grid_duration {m : ℤ} (hm : 1 ≤ m) (k : ℕ) (j : ℤ) :
    duration (atGrid k j) (atGrid k (j+m)) = gridWidth k m := by
  rw [duration,← grid_add hm,add_sub_cancel_left,Real.toNNReal_coe]

def level (r : ℝ) (N k : ℕ) (j m i : ℤ) :=
  cellParameter (cellParameter (cellParameter (cellParameter r ((N:ℤ)-k)) j) m) i

def GridEvent (q ε C p r : ℝ) (N : ℕ) (ρ : Timeline) :=
  ∀ (k : ℕ) (j m i : ℤ), 1 ≤ m →
    Block q ε (gridWidth k m) C p (level r N k j m i) i (ρ (atGrid k j,atGrid k (j+m)))

theorem grid_event (h : Endpoint.Hypotheses) (hq : Cone q) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ N : ℕ, ∀ r : ℝ, 1 ≤ r →
      Except process (C*factor*factor*factor*factor*exp (-r)) (GridEvent q ε C p r N) := by
  obtain ⟨C,p,hC,hp,hh⟩ := block h hq hε hε'
  refine ⟨C,p,hC,hp,?_⟩
  intro N r hr
  have hf := zero_lt_one.trans_le factor_one
  have hc := zero_lt_one.trans_le hC
  let P (k : ℕ) (j m i : ℤ) (u : ℝ) (ρ : Timeline) := 1 ≤ m →
    Block q ε (gridWidth k m) C p u i (ρ (atGrid k j,atGrid k (j+m)))
  let Q (k : ℕ) (j m : ℤ) (u : ℝ) (ρ : Timeline) := ∀ i, P k j m i (cellParameter u i) ρ
  let V (k : ℕ) (j : ℤ) (u : ℝ) (ρ : Timeline) := ∀ m, Q k j m (cellParameter u m) ρ
  let W (l : ℤ) (u : ℝ) (ρ : Timeline) :=
    ∀ j, V ((N:ℤ)-l).toNat j (cellParameter u j) ρ
  have hP (k : ℕ) (j m i : ℤ) (u : ℝ) (hu : 1 ≤ u) :
      Except process (C*exp (-u)) (P k j m i u) := by
    by_cases hm : 1 ≤ m
    · have hs := clock_law (atGrid k j) (atGrid k (j+m))
      rw [grid_duration hm] at hs
      exact ((hh _ ((tick_one k).trans (width_le hm _)) u hu i).pull hs).imp (fun _ hg _ => hg)
    unfold P
    exact (Endpoint.Except.of_ae (ae_of_all _ fun _ e => (hm e).elim)).mono (by positivity)
  have hQ k j m u hu := aggregate hc.le (P k j m) (r := u) hu (hP k j m)
  have hV k j u hu := aggregate (mul_pos hc hf).le (Q k j) (r := u) hu (hQ k j)
  have hW l u hu := aggregate (mul_pos (mul_pos hc hf) hf).le (V ((N:ℤ)-l).toNat)
    (r := u) hu (hV _)
  apply (aggregate (by positivity) W hr hW).imp
  intro ρ he k j m i hm
  have hg := he ((N:ℤ)-k)
  simp only [W,sub_sub_cancel,Int.toNat_natCast] at hg
  exact hg j m i hm

end
end KPZ.Comparison.Shape
