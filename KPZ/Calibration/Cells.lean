module

public import KPZ.PointScore
public import KPZ.Pressure

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Calibration

def cell (m : ℕ) (j : ℤ) : Box := Finset.Ico (j*m) (j*m + m)

def cellMax (m : ℕ) (j : ℤ) (ω : Slice) := (cell m j).sup (fun x => seed x ω)

def cellWeight (m : ℕ) (j : ℤ) (q : ℝ) (t : ℝ≥0) (ω : Slice) :=
  exp (q * ((cellMax m j ω : ℝ) - speed*t))

def cellMGF (m : ℕ) (q : ℝ) (t : ℝ≥0) := ∫ ω, cellWeight m 0 q t ω ∂clocks t

variable {m : ℕ} {q : ℝ} {j x : ℤ} {ω : Slice}

theorem mem_cell (hm : 0 < m) (x : ℤ) : x ∈ cell m (x/m) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  rw [cell,Finset.mem_Ico]
  simpa [add_mul] using And.intro (Int.ediv_mul_le x hm'.ne') (Int.lt_ediv_add_one_mul_self x hm')

theorem zero_mem_cell (hm : 0 < m) : 0 ∈ cell m 0 := by simpa using mem_cell hm 0

theorem cell_nonempty (hm : 0 < m) (j : ℤ) : (cell m j).Nonempty :=
  ⟨j*m,Finset.mem_Ico.mpr ⟨le_rfl,lt_add_of_pos_right _ (by exact_mod_cast hm)⟩⟩

theorem cell_maximum (hm : 0 < m) (j : ℤ) (ω : Slice) :
    ∃ x ∈ cell m j, cellMax m j ω = seed x ω :=
  Finset.exists_mem_eq_sup _ (cell_nonempty hm j) _

theorem seed_le_cellMax (hx : x ∈ cell m j) (ω : Slice) : seed x ω ≤ cellMax m j ω :=
  Finset.le_sup (f := fun x => seed x ω) hx

@[fun_prop] theorem measurable_cellMax (m : ℕ) (j : ℤ) : Measurable (cellMax m j) := by
  suffices ∀ B : Box, Measurable (fun ω => B.sup (fun x => seed x ω)) from this _
  intro B
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    simp only [Finset.sup_insert]
    exact (measurable_seed a).sup ih

@[fun_prop] theorem measurable_cellWeight (m : ℕ) (j : ℤ) (q : ℝ) (t : ℝ≥0) :
    Measurable (cellWeight m j q t) := by
  unfold cellWeight
  fun_prop

theorem cell_shift (m : ℕ) (j : ℤ) (ω : Slice) :
    cellMax m 0 (relabel (Equiv.addRight (j*m)) ω) = cellMax m j ω := by
  unfold cellMax
  simp only [seed_shift]
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    exact seed_le_cellMax (by simp [cell] at hx ⊢; omega) _
  · apply Finset.sup_le
    intro y hy
    have hm : y - j*m ∈ cell m 0 := by simp [cell] at hy ⊢; omega
    simpa using Finset.le_sup (f := fun x => seed (x+j*m) ω) hm

theorem cellWeight_integrable (hm : 0 < m) (j : ℤ) (hq : 0 ≤ q) (t : ℝ≥0) :
    Integrable (cellWeight m j q t) (clocks t) := by
  have hi := integrable_finsetSum (cell m j) (fun x _ => seed_exp_integrable t x hq)
  apply hi.mono' (measurable_cellWeight _ _ _ _).aestronglyMeasurable
  refine Eventually.of_forall fun ω => ?_
  obtain ⟨x,hx,he⟩ := cell_maximum hm j ω
  rw [cellWeight,Real.norm_of_nonneg (exp_pos _).le,he]
  apply le_trans _ (Finset.single_le_sum (fun _ _ => (exp_pos _).le) hx)
  exact exp_monotone (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg speed_pos.le t.coe_nonneg)) hq)

theorem cellWeight_integral (m : ℕ) (j : ℤ) (q : ℝ) (t : ℝ≥0) :
    (∫ ω, cellWeight m j q t ω ∂clocks t) = cellMGF m q t := by
  have he := integral_preserving (relabel_clocks (Equiv.addRight (j*m)) t)
    (measurable_cellWeight m 0 q t)
  simpa [cellWeight,cell_shift,cellMGF] using he

theorem cellMGF_lower (hm : 0 < m) (hq : 0 ≤ q) (t : ℝ≥0) :
    centeredMGF q t ≤ cellMGF m q t := by
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => (exp_pos _).le)
    (cellWeight_integrable hm 0 hq t)
  exact Eventually.of_forall fun ω => exp_monotone (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Nat.cast_le.mpr (seed_le_cellMax (zero_mem_cell hm) ω)) _) hq)

theorem cellMGF_pos (hm : 0 < m) (hq : 0 ≤ q) (t : ℝ≥0) : 0 < cellMGF m q t := by
  apply lt_of_lt_of_le _ (cellMGF_lower hm hq t)
  rw [centeredMGF_eq]
  exact div_pos (partition_pos hq t) (exp_pos _)

theorem cell_join (hm : 0 < m) (s t : ℝ≥0) :
    ∀ᵐ p ∂(clocks s).prod (clocks t), ∃ (j x y : ℤ) (k : ℕ),
      x ∈ cell m 0 ∧ y ∈ cell m j ∧ passageScore x y p.1 = ↑k ∧
      cellMax m 0 (join p) ≤ k + cellMax m j p.2 := by
  filter_upwards [(join_clocks s t).quasiMeasurePreserving.ae (finite_depth (s+t)),
    Measure.quasiMeasurePreserving_fst.ae (finite_depth s),
    Measure.quasiMeasurePreserving_snd.ae (finite_depth t)] with p hj ha hb
  obtain ⟨x,hx,ex⟩ := cell_maximum hm 0 (join p)
  obtain ⟨B,w,hw,ew⟩ := (hj x).attained
  obtain ⟨u,v,rfl,hu,hv⟩ := (show Path (p.1 B ++ p.2 B) x w from hw).split
  let y := endpoint x u
  have he : (score u : WithBot ℕ) ≤ passageScore x y p.1 :=
    (fromSite_score (ha x)).mp ⟨B,u,hu,by unfold y; rw [endpoint_disp]; omega,le_rfl⟩
  cases hk : passageScore x y p.1 using WithBot.recBotCoe with
  | bot => rw [hk] at he; exact (WithBot.not_coe_le_bot _ he).elim
  | coe k =>
    refine ⟨y/m,x,y,k,hx,mem_cell hm y,hk,?_⟩
    rw [hk] at he
    rw [ex,← ew,score_append]
    exact Nat.add_le_add (WithBot.coe_le_coe.mp he) (hv.le_best.trans
      (((hb y).le_seed B).trans (seed_le_cellMax (mem_cell hm y) _)))

end Calibration

end
end KPZ
