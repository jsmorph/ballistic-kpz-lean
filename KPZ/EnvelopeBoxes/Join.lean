module

public import KPZ.EnvelopeBoxes.Halves

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

open Comparison.Endpoint HeightMoments
variable {n l : ℕ} {z : ℤ} {ω : Sample l} {ν : Sample n} {r : ℝ}

theorem reachable {x y : ℤ} (hc : Coherent ν)
    (h : passageScore x y (slab 0 n ν) ≠ ⊥) :
    Passage ν {x} {y} (speed*n) := by
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp h
  obtain ⟨D,w,hp,he,_⟩ := score_has_path hk.symm
  have ho : slab 0 n ν ∈ offer n x y (speed*n+1) :=
    ⟨D,0,⟨w,hp,he,Nat.zero_le _⟩,by simp⟩
  obtain ⟨B,P,hP,hx,hy,_⟩ := trip_of_offer hc ho
  refine ⟨B,P,hP,hx,hy,?_⟩
  intro i j _ hij hj
  obtain ⟨k,_,hk⟩ := hP.leg hij hj
  change charge P i j ≤ _
  rw [hk,Barrier.span]
  refine (sub_le_self _ (Nat.cast_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (Nat.cast_nonneg _)).trans
    (Nat.cast_le.mpr hj)) speed_pos.le

theorem viable (hn : 0 < n) (hx : |(y:ℝ)-x| ≤ 3/4*n) :
    Except (grid 1 n) (exp (-(n:ℝ)/64)) (fun ω => Passage ω {x} {y} (speed*n)) := by
  have hp : 0 < (n:ℝ≥0) := by exact_mod_cast hn
  have he : Except (clocks n) (exp (-(n:ℝ)/64)) (fun ω => passageScore x y ω ≠ ⊥) := by
    simp only [Comparison.Endpoint.Except,ne_eq,not_not]
    apply (inaccessible_le hp (by norm_num : (3/4:ℝ) < 1) (by simpa using hx)).trans
    rw [reachRate,NNReal.coe_natCast]
    exact le_of_eq (congrArg exp (by ring))
  have hl : MeasurePreserving (slab 0 n) (grid 1 n) (clocks n) := by
    simpa using slab_law (Nat.zero_le n) le_rfl
  exact (he.pull hl).eventually ((coherent_ae 1 n).mono fun _ h => reachable h)

theorem path_le (h : Passage ν {x} {y} (speed*n)) (hr : cost {x} {y} ν < r) :
    Passage ν {x} {y} r :=
  (le_total r (speed*n)).elim (passage_of_cost_lt hr) h.mono

theorem crossing_append {D : Box} (hω : Crossing D ω {x} {y} r)
    (hν : Crossing D ν {y} {z} s) : Crossing D (Fin.append ω ν) {x} {z} (r+s) := by
  obtain ⟨P,hp,hx,hy,hl⟩ := hω
  obtain ⟨Q,hq,hy',hz,hr⟩ := hν
  rw [Set.mem_singleton_iff] at hy hy'
  have he : P.site l = (postpone l Q).site l := by simp [postpone,hy,hy']
  have hh : Low (postpone l Q) l (l+n) s := fun i j hi hij hj =>
    hr (i-l) (j-l) (by omega) (by omega) (by omega)
  refine ⟨glue P (postpone l Q) l,⟨?_,?_⟩,?_,?_,hl.glue hh (Nat.zero_le l) (Nat.le_add_right _ _)⟩
  · intro i hi
    rcases le_total i l with h|h
    · rw [site_left _ _ h]
      exact hp.1 _ h
    rw [site_right he h]
    exact hq.1 (i-l) (by omega)
  · refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · simp only [Fin.append_left,Fin.val_castAdd]
      rw [site_left _ _ i.isLt.le,site_left _ _ i.isLt,cost_left _ _ i.isLt,
        cost_left _ _ i.isLt.le]
      exact hp.2 i
    · simp only [Fin.append_right,Fin.val_natAdd]
      have h₁ := Nat.le_add_right l j.val
      have h₂ := Nat.le_succ_of_le h₁
      rw [site_right he h₁,site_right he h₂,cost_right _ _ h₂,cost_right _ _ h₁,
        add_sub_add_right_eq_sub]
      simpa only [postpone,Nat.succ_eq_add_one,Nat.add_sub_cancel_left,add_assoc] using hq.2 j
  · rw [site_left _ _ (Nat.zero_le l)]
    exact hx
  · rw [site_right he (Nat.le_add_right _ _)]
    simpa [postpone] using hz

theorem append_passage (hω : Coherent ω) (hν : Coherent ν)
    (ha : Passage ω {x} {y} r) (hb : Passage ν {y} {z} s) :
    Passage (Fin.append ω ν) {x} {z} (r+s) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  exact ⟨A ∪ B,crossing_append (hA.widen hω Finset.subset_union_left)
    (hB.widen hν Finset.subset_union_right)⟩

theorem append_cost (hω : Coherent ω) (hν : Coherent ν)
    (ha : Passage ω {x} {y} (speed*l)) (hb : Passage ν {y} {z} (speed*n)) :
    cost {x} {z} (Fin.append ω ν) ≤ cost {x} {y} ω + cost {y} {z} ν := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have h := append_passage hω hν
    (path_le ha (show cost {x} {y} ω < cost {x} {y} ω + ε/2 by linarith))
    (path_le hb (show cost {y} {z} ν < cost {y} {z} ν + ε/2 by linarith))
  exact h.bound.trans_eq (by ring)

end
end KPZ.EnvelopeBoxes
