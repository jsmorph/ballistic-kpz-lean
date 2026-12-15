module

public import KPZ.SlabGraph.Moments
public import KPZ.Barrier.Mean

@[expose] public section

namespace KPZ.SlabGraph

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields BoxBounds Comparison.Endpoint
noncomputable section

variable {n s : ℕ} {a b A u v C D K q δ ε : ℝ} {x y : ℤ}

open Barrier
variable {m : ℕ} {ω : Slice}

def scoreIn (m : ℕ) (x y : ℤ) (ω : Slice) : ℕ :=
  sSup (insert 0 {k | Leg (ω (window x m)) x y k})

def edge (s m : ℕ) (a : ℝ) (x y : ℤ) (ω : Slice) :=
  (speed * s - scoreIn m x y ω) / a

def reference (s : ℕ) (a : ℝ) (x y : ℤ) := B s (y-x) / a

theorem reference_nonneg (ha : 0 < a) (s : ℕ) (x y : ℤ) : 0 ≤ reference s a x y :=
  div_nonneg (B_nonneg _ _) ha.le

open scoped Witness in
@[fun_prop] theorem measurable_edge (s m : ℕ) (a : ℝ) (x y : ℤ) :
    Measurable (edge s m a x y) := by
  exact (Measurable.of_discrete (f := fun r : History =>
      (speed * s - (sSup (insert 0 {k | Leg r x y k}) : ℕ)) / a)).comp
        (measurable_pi_apply (window x m))

private theorem bounded (ω : Slice) (x y : ℤ) (m : ℕ) :
    BddAbove (insert 0 {k | Leg (ω (window x m)) x y k}) := by
  refine ⟨best (ω (window x m)) x,?_⟩
  rintro _ (rfl | ⟨w,h,_,hk⟩)
  · exact Nat.zero_le _
  · exact hk.trans h.le_best

theorem scoreIn_mem (ω : Slice) (x y : ℤ) (m : ℕ) :
    scoreIn m x y ω = 0 ∨ Leg (ω (window x m)) x y (scoreIn m x y ω) :=
  Nat.sSup_mem ⟨0,Or.inl rfl⟩ (bounded ω x y m)

theorem le_scoreIn {k : ℕ} (hk : Leg (ω (window x m)) x y k) : k ≤ scoreIn m x y ω :=
  le_csSup (bounded ω x y m) (Or.inr hk)

theorem scoreIn_le (m : ℕ) (y : ℤ) (hd : FiniteDepth ω x) :
    (scoreIn m x y ω:ℝ) ≤ score0 x y ω := by
  rcases scoreIn_mem ω x y m with h|h
  · simpa [h] using score0_nonneg x y ω
  obtain ⟨k,hk,h₁⟩ := Intervals.score_above
    ((Reversal.score_threshold hd).mpr ⟨_,h⟩)
  rw [score0_eq hk]
  exact Nat.cast_le.mpr h₁

theorem edge_agrees (hc : Consistent ω) (h : Decision m x ω)
    (s : ℕ) (a : ℝ) (y : ℤ) : edge s m a x y ω = Q0 s x y ω / a := by
  have hh : (scoreIn m x y ω:ℝ) = score0 x y ω := by
    refine le_antisymm (scoreIn_le m y h.finite) ?_
    rcases eq_or_ne (passageScore x y ω) ⊥ with he|he
    · simp [score0,he]
    obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp he
    rw [score0_eq hk.symm,Nat.cast_le]
    obtain ⟨D,w,hw,hy,he⟩ := score_has_path hk.symm
    obtain ⟨q,hq,h₁,h₂,_⟩ := hw.insert (hc.sublist (Finset.subset_union_left (s₂ := window x m)))
    have hh : window x q.length ⊆ window x m := fun i hi => mem_window.mpr
      ((mem_window.mp hi).trans (Nat.cast_le.mp (h.length hq)))
    have hl := hq.localize hh
    rw [hc _ _ Finset.subset_union_right] at hl
    exact le_scoreIn ⟨q,hl,h₁.trans hy,he.ge.trans h₂⟩
  rw [edge,hh,Q0,NNReal.coe_natCast]

theorem edge_failure (h : 20*s ≤ m) (x y : ℤ) (a : ℝ) :
    Except (clocks s) (exp (-(s:ℝ))) fun ω => edge s m a x y ω = Q0 s x y ω / a := by
  have hp : Except (clocks s) (exp (-(s:ℝ))) (Decision (10*((s:ℝ)+s)) x) :=
    by simpa only [Comparison.Endpoint.Except,NNReal.coe_natCast] using decision_bound_prob s s x
  have hh : 10*((s:ℝ)+s) ≤ m := by
    have he : 20*(s:ℝ) ≤ m := by exact_mod_cast h
    linarith
  exact hp.eventually ((clocks_consistent s).mono fun ω hc hω =>
    edge_agrees hc (fun D => (hω D).trans hh) s a y)

end

end KPZ.SlabGraph
