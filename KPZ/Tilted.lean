module

public import KPZ.Split
public import KPZ.TiltChoice

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter Topology
open scoped NNReal ENNReal
noncomputable section

def tiltScore (p : ℝ) (w : List Move) := (score w : ℝ) + p * disp w

def tiltBest (p : ℝ) (r : History) (x : ℤ) : ℝ :=
  evolve 1 (fun y => p * (y-x)) r.reverse x

def tilted (p : ℝ) (x : ℤ) (ω : Slice) : ℝ := ⨆ B, tiltBest p (ω B) x

variable {r s : History} {x : ℤ} {w : List Move} {ω : Slice}

theorem tiltScore_append (p : ℝ) (u v : List Move) :
    tiltScore p (u ++ v) = tiltScore p u + tiltScore p v := by
  unfold tiltScore
  rw [score_append,disp_append,Nat.cast_add,Int.cast_add]
  ring

theorem Path.le_tiltBest (h : Path r x w) (p : ℝ) : tiltScore p w ≤ tiltBest p r x := by
  simpa [tiltScore,tiltBest,endpoint_disp,add_comm] using
    (h.le_height (1 : ℝ) (fun y => p * (y-x)))

theorem tiltBest_attained (p : ℝ) (r : History) (x : ℤ) :
    ∃ w, Path r x w ∧ tiltBest p r x = tiltScore p w := by
  obtain ⟨w,h,e⟩ := height_attained (1 : ℝ) (fun y => p * (y-x)) r x
  exact ⟨w,h,by simpa [tiltScore,tiltBest,endpoint_disp,add_comm] using e⟩

theorem tiltBest_mono (p : ℝ) (h : r.Sublist s) (x : ℤ) :
    tiltBest p r x ≤ tiltBest p s x := by
  obtain ⟨w,hw,e⟩ := tiltBest_attained p r x
  obtain ⟨v,hv,he,hs,_⟩ := hw.insert h
  rw [endpoint_disp,endpoint_disp,add_right_inj] at he
  rw [e]
  apply le_trans _ (hv.le_tiltBest p)
  unfold tiltScore
  rw [he]
  exact add_le_add (Nat.cast_le.mpr hs) le_rfl

theorem tiltBest_nonneg (p : ℝ) (r : History) (x : ℤ) : 0 ≤ tiltBest p r x := by
  simpa [tiltBest,evolve] using tiltBest_mono p (List.nil_sublist r) x

theorem tiltBest_one (r : History) :
    tiltBest 1 r 0 = (Tilt.optimum r 0 : ℝ) := by
  obtain ⟨w,hw,he⟩ := tiltBest_attained 1 r 0
  obtain ⟨v,hv,hg⟩ := height_attained (1 : ℤ) id r 0
  apply le_antisymm
  · have h := Int.cast_le (R := ℝ) |>.mpr (hw.le_height (1 : ℤ) id)
    rw [he]
    simpa [Tilt.optimum,tiltScore,disp,add_comm] using h
  · apply le_trans _ (hv.le_tiltBest 1)
    rw [Tilt.optimum,hg]
    simp [tiltScore,disp,add_comm]

theorem tiltScore_upper (p : ℝ) (w : List Move) :
    tiltScore p w ≤ (1+|p|) * w.length := by
  have h : (disp w).natAbs + score w ≤ w.length := by simpa [disp] using decision_bound 0 w
  have h₁ : (score w : ℝ) ≤ w.length := by exact_mod_cast (show score w ≤ w.length by omega)
  have h₂ : |(disp w : ℝ)| ≤ w.length := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast (show (disp w).natAbs ≤ w.length by omega)
  have hm := mul_le_mul_of_nonneg_left h₂ (abs_nonneg p)
  rw [← abs_mul] at hm
  unfold tiltScore
  linarith [le_abs_self (p * disp w)]

theorem tiltBest_upper (p : ℝ) (r : History) (x : ℤ) :
    tiltBest p r x ≤ (1+|p|) * depth r x := by
  obtain ⟨w,hw,e⟩ := tiltBest_attained p r x
  rw [e]
  exact (tiltScore_upper p w).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw.le_depth) (by positivity))

@[fun_prop] theorem measurable_tilted (p : ℝ) (x : ℤ) : Measurable (tilted p x) :=
  Measurable.iSup fun B => (show Measurable (fun r => tiltBest p r x) from
    .of_discrete).comp (measurable_pi_apply B)

theorem FiniteDepth.le_tilted (h : FiniteDepth ω x) (p : ℝ) (B : Box) :
    tiltBest p (ω B) x ≤ tilted p x ω := by
  obtain ⟨n,hn⟩ := h
  apply le_ciSup _ B
  refine ⟨(1+|p|)*(n : ℝ),?_⟩
  rintro _ ⟨A,rfl⟩
  exact (tiltBest_upper _ _ _).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (hn A)) (by positivity))

theorem FiniteDepth.tilted_nonneg (h : FiniteDepth ω x) (p : ℝ) : 0 ≤ tilted p x ω :=
  (tiltBest_nonneg _ _ _).trans (h.le_tilted p ∅)

theorem FiniteDepth.tilted_stabilizes (h : FiniteDepth ω x) (hc : Consistent ω) :
    ∀ᶠ B : Box in atTop, ∀ p, tiltBest p (ω B) x = tilted p x ω := by
  obtain ⟨n,hn⟩ := id h
  filter_upwards [eventually_ge_atTop (window x n)] with B hb
  intro p
  refine le_antisymm (h.le_tilted p B) (ciSup_le fun A => ?_)
  apply (tiltBest_mono p (hc.sublist (Finset.subset_union_left (s₂ := B))) x).trans
  obtain ⟨w,hw,e⟩ := tiltBest_attained p (ω (A ∪ B)) x
  rw [e,← hc B (A ∪ B) Finset.subset_union_right]
  apply Path.le_tiltBest
  apply hw.localize
  intro y hy
  exact hb (mem_window.mpr ((mem_window.mp hy).trans (hw.le_depth.trans (hn _))))

theorem FiniteDepth.tilted_attained (h : FiniteDepth ω x) (hc : Consistent ω) (p : ℝ) :
    ∃ B w, Path (ω B) x w ∧ tilted p x ω = tiltScore p w := by
  obtain ⟨B,hB⟩ := (h.tilted_stabilizes hc).exists
  obtain ⟨w,hw,e⟩ := tiltBest_attained p (ω B) x
  exact ⟨B,w,hw,(hB p).symm.trans e⟩

end
end KPZ
