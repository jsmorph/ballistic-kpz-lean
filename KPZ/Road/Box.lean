module

public import KPZ.Road.Bridge
public import KPZ.Road.Repeat

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

def localBlock (j x : ℤ) (m : ℕ) (ω : Inputs) :=
  reindex (Equiv.addRight x) (Penalty.window ω.1 j m)

theorem localBlock_law (Λ m : ℕ) (j x : ℤ) :
    MeasurePreserving (localBlock j x m) (inputs Λ) (law Λ m) :=
  (reindex_law Λ m (Equiv.addRight x)).comp ((world_window Λ j m).comp (bits_law Λ))

structure BoxFits (f : Frame) (j x : ℤ) (m R : ℕ) : Prop where
  start : |(x:ℝ) - f.slope*j| ≤ 1
  track : R + 1 + |f.slope| * m ≤ f.radius
  time : (m:ℝ) ≤ 10 * f.time
  space : R + 1 + |f.slope| * m ≤ 10 * f.space

variable {f : Frame} {Λ n m R : ℕ} {i j x y : ℤ}

theorem BoxFits.close (h : BoxFits f j x m R) (hi : j ≤ i) (hi' : i ≤ j+m)
    (hy : y.natAbs ≤ R) :
    |((x+y:ℤ):ℝ) - f.slope*i| ≤ R + 1 + |f.slope| * m := by
  have hh : |(j:ℝ)-i| ≤ m := by
    rw [abs_le]
    exact_mod_cast (show -(m:ℤ) ≤ j-i ∧ j-i ≤ m by omega)
  have hs : |f.slope*((j:ℝ)-i)| ≤ |f.slope| * m := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  rw [Int.cast_add,show (x:ℝ)+y-f.slope*i =
    ((y:ℝ)+(x-f.slope*j)) + f.slope*(j-i) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_cast_iff.mpr hy) h.start)) hs)

theorem BoxFits.near (h : BoxFits f j x m R) (hi : j ≤ i) (hi' : i ≤ j+m)
    (k : Fin m) (hy : y.natAbs ≤ R) : f.Near i (j+k.val,x+y) := by
  refine ⟨le_trans ?_ h.time,(h.close hi hi' hy).trans h.space⟩
  rw [abs_le]
  exact_mod_cast (show -(m:ℤ) ≤ j+k.val-i ∧ j+k.val-i ≤ m by omega)

theorem BoxFits.record_eq (h : BoxFits f j x m R) (hi : j ≤ i) (hi' : i < j+m)
    {ω ω' : Inputs} (ha : ∀ p, f.Support i p → Agree ω ω' p) :
    record R (localBlock j x m ω) = record R (localBlock j x m ω') := by
  funext k y
  have hy : y.val.natAbs ≤ R := by simpa using mem_window.mp y.property
  have he := (ha (j+k.val,x+y.val) ⟨h.near hi hi'.le k hy,
    h.near (by omega) (by omega) k hy⟩).1
  rw [add_comm x] at he
  exact he

def BoxFits.path (h : BoxFits f j x m R) (Λ : ℕ) (hy : y.natAbs ≤ m) (hr : y.natAbs ≤ R) :
    Piece f j m where
  site ω i := x + loc (winner Λ hy hr (record R (localBlock j x m ω))) (i-j).toNat
  measurable i _ _ := by
    have hu : Measurable (fun b : Record m R => x + loc (winner Λ hy hr b) (i-j).toNat) :=
      Measurable.of_discrete
    exact hu.comp ((measurable_record m R).comp (localBlock_law Λ m j x).measurable)
  steps ω i hi hi' := by
    rw [add_sub_add_left_eq_sub,show (i+1-j).toNat = (i-j).toNat+1 by omega]
    exact loc_step_abs _ (by omega)
  tracks ω i hi hi' := by
    have hc := (winner_spec Λ hy hr (localBlock j x m ω)).2.1 (i-j).toNat (by omega)
    rw [zero_add] at hc
    exact (h.close hi hi' hc).trans h.track
  locality ω ω' i hi hi' ha := by rw [h.record_eq hi hi' ha]; exact ⟨rfl,rfl⟩

theorem BoxFits.path_sites (h : BoxFits f j x m R) (Λ : ℕ) (hy : y.natAbs ≤ m) (hr : y.natAbs ≤ R)
    (ω : Inputs) (i : ℕ) : (h.path Λ hy hr).site ω (j+i) =
      x + loc (winner Λ hy hr (record R (localBlock j x m ω))) i := by
  simp [path]

theorem BoxFits.path_endpoints (h : BoxFits f j x m R) (Λ : ℕ) (hy : y.natAbs ≤ m)
    (hr : y.natAbs ≤ R) (ω : Inputs) :
    (h.path Λ hy hr).site ω j = x ∧ (h.path Λ hy hr).site ω (j+m) = x+y := by
  constructor
  · simpa using h.path_sites Λ hy hr ω 0
  · rw [h.path_sites,loc_last,(winner_spec Λ hy hr _).1]

theorem BoxFits.path_charge (h : BoxFits f j x m R) (Λ : ℕ) (hy : y.natAbs ≤ m)
    (hr : y.natAbs ≤ R) (ω : Inputs) :
    (h.path Λ hy hr).chargeAt Λ ω =
      v Λ * (tau Λ:ℝ) * m - bridgeGain Λ (localBlock j x m ω) R y := by
  have hw := travel_word Λ ω.1 ((h.path Λ hy hr).site ω) j x
    (winner Λ hy hr (record R (localBlock j x m ω))) (fun i _ => h.path_sites Λ hy hr ω i)
  have he := (winner_spec Λ hy hr (localBlock j x m ω)).2.2
  unfold localBlock at he
  rw [reward_translate,zero_add] at he
  rw [Piece.chargeAt,hw,localBlock,he]

theorem BoxFits.path_mean (h : BoxFits f j x m R) (Λ : ℕ) (hy : y.natAbs ≤ m)
    (hr : y.natAbs ≤ R) :
    (h.path Λ hy hr).mean Λ = v Λ * (tau Λ:ℝ) * m - bridgeMean Λ m R y := by
  have hi : Integrable (fun ω => bridgeGain Λ (localBlock j x m ω) R y) (inputs Λ) :=
    (localBlock_law Λ m j x).integrable_comp_of_integrable (integrable_bridge Λ hy hr)
  unfold Piece.mean bridgeMean
  simp only [path_charge]
  rw [integral_sub (integrable_const _) hi,
    integral_preserving (localBlock_law Λ m j x) (measurable_bridge Λ m R y)]
  simp

end
end KPZ.Road
