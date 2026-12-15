module

public import KPZ.BoxBounds.Pairs

@[expose] public section

namespace KPZ.BoxBounds

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open ClockPath Intervals HeightMoments Barrier Barrier.RealTime
noncomputable section

variable {n : ℕ} {a b c s u v : ℝ} {x y : ℤ} {w : ℝ → Slice} {B : Box}


open Comparison.Endpoint Fields

variable {A T D r m : ℝ}

theorem reach (hs : 0 ≤ s) (hw : Scale A r m) (hn : Near r m n x y) :
    Except process (exp (-r/64)) (fun ξ => Reach (clocksAt ξ) s (s+n) x y) := by
  rcases hn.2 with rfl|⟨h₁,h₂⟩
  · exact (Except.of_ae (μ := process)
      (Eventually.of_forall fun ξ => (show Reach (clocksAt ξ) s (s+n) x x
        from ⟨∅,Leg.wait _ _⟩))).mono (exp_pos _).le
  have h₃ : 0 < (n:ℝ) := by linarith only [h₁,hw.base]
  have h₄ : (0:ℝ≥0) < n := by exact_mod_cast h₃
  have h₅ : |(y:ℝ)-x| ≤ 1/2*((n:ℝ≥0):ℝ) := by
    rw [NNReal.coe_natCast]
    linarith only [h₁,h₂,hw.width_le]
  have he : Except (clocks n) (exp (-r/64)) (fun ω => passageScore x y ω ≠ ⊥) := by
    simp only [Comparison.Endpoint.Except,ne_eq,not_not]
    refine (inaccessible_le h₄ (by norm_num : (1/2:ℝ) < 1) h₅).trans (exp_le_exp.mpr ?_)
    rw [NNReal.coe_natCast,reachRate]
    linarith only [h₁]
  have hl := read_law hs (le_add_of_nonneg_right h₃.le)
  rw [add_sub_cancel_left,Real.toNNReal_natCast] at hl
  apply (he.pull hl).imp
  intro ξ hξ
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp hξ
  obtain ⟨D,w,hp,he,_⟩ := score_has_path hk.symm
  exact ⟨D,w,hp,he,Nat.zero_le _⟩

private theorem eventual_clear (T D : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ r : ℝ in atTop, ∀ (A m s : ℝ), Scale A r m → 0 ≤ s →
      ∀ B : Box, (B.card:ℝ) ≤ D*r →
      Except process (exp (-r/128)) (fun ξ => AllReach T r m s B (clocksAt ξ)) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℕ) (1/128)
    (by norm_num)).const_mul (count T D)
  rw [mul_zero] at hh
  filter_upwards [eventually_ge_atTop 8,hh.eventually_lt_const zero_lt_one]
    with r hr he A m s hw hs B hB
  let F := fun i : Test => fun ξ => Reach (clocksAt ξ) (s+i.1.1) (s+i.1.1+i.1.2) i.2.1 i.2.2
  have hf : ∀ i ∈ tests T r m B, Except process (exp (-r/64)) (F i) :=
    fun i hi => reach (by positivity) hw (tests_near hi hw.base)
  refine (Drift.all_except hf).eventually ?_ |>.mono ?_
  · filter_upwards [regular_history] with ξ hξ hall a b x y h
    by_cases hxy : x = y
    · subst y
      exact ⟨∅,Leg.wait _ _⟩
    have hl := (h.2.2.2.2.2.2.resolve_left hxy).1
    obtain ⟨i,n,hi,hi'⟩ := h.inside hr (by linarith)
    exact Reach.widen hξ (hall _ hi) hi'.start
      (le_add_of_nonneg_right (Nat.cast_nonneg _)) hi'.stop
  · refine (mul_le_mul_of_nonneg_right (tests_card hT hw.base hB m) (exp_pos _).le).trans ?_
    rw [show -r/64=-(1/128)*r+ -r/128 by ring,exp_add,← mul_assoc,mul_assoc (count T D)]
    apply mul_le_of_le_one_left (exp_pos _).le
    rw [← rpow_natCast]
    exact he.le

theorem clear (D : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A r m s : ℝ), Scale A r m → 0 ≤ s →
      ∀ B : Box, (B.card:ℝ) ≤ D*r →
      process.real {ξ | ¬AllReach T r m s B (clocksAt ξ)} ≤ C*exp (-r/128) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((eventual_clear T D hT).and (eventually_ge_atTop 1))
  refine ⟨exp (R/128),exp_pos _,?_⟩
  intro A r m s hm hs B hB
  rcases le_total R r with h|h
  · exact ((hR _ h).1 _ _ _ hm hs B hB).mono (le_mul_of_one_le_left (exp_pos _).le
      (one_le_exp (by linarith [(hR R le_rfl).2])))
  apply le_trans measureReal_le_one
  rw [← exp_add]
  exact one_le_exp (by linarith)

end

end KPZ.BoxBounds
