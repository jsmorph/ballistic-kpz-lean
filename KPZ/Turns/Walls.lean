module

public import KPZ.Turns.Strong

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

def entry (n : ℕ) (z : ℝ) (S U : Set ℤ) (r : History) :=
  ⨆ x ∈ S, ⨆ y ∈ U, ⨆ k, ⨆ _ : Leg r x y k, gain z n k

def wall (z : ℝ) (S U : Set ℤ) (a : ℤ) (r : Rows) :=
  factor (z*speed)*peak Cut (PressureBlocks.free z S {a}) (PressureBlocks.free z {a} U) r

variable {a b x y : ℤ} {p : List Move} {n k : ℕ} {z : ℝ} {S U : Set ℤ}
  {r : History} {t : Rows} {D E : Box}

theorem path_or_wall (h : Path r x p) (h₁ : a ≤ x) (h₂ : x ≤ b) :
    Path (restrict (Finset.Icc a b) r) x p ∨
      ∃ u v : List Move, p=u++v ∧ (endpoint x u=a ∨ endpoint x u=b) := by
  induction h with
  | nil => exact Or.inl (.nil _)
  | skip h _ ih =>
    rcases ih h₁ h₂ with hp|hp
    · left
      rw [restrict_cons]
      split
      · exact .skip h hp
      exact hp
    exact Or.inr hp
  | @act x r w m _ ih =>
    rcases h₁.eq_or_lt with h₁|h₁
    · exact Or.inr ⟨[],_,rfl,Or.inl h₁.symm⟩
    rcases h₂.eq_or_lt with h₂|h₂
    · exact Or.inr ⟨[],_,rfl,Or.inr h₂⟩
    have ha : a ≤ m.dest x := by cases m <;> simp only [Move.dest] <;> omega
    have hb : m.dest x ≤ b := by cases m <;> simp only [Move.dest] <;> omega
    rcases ih ha hb with hp|⟨u,v,rfl,hh⟩
    · left
      rw [restrict_cons,ite_eq_left (Finset.mem_Icc.mpr ⟨h₁.le,h₂.le⟩)]
      exact .act _ hp
    exact Or.inr ⟨m::u,v,rfl,hh⟩

theorem wall_weight (hz : 0 ≤ z) {u v : List Move} (hp : Path t.flatten x (u++v))
    (hx : x ∈ S) (hy : endpoint x (u++v) ∈ U) (hk : k ≤ score (u++v))
    (ha : endpoint x u=a) :
    gain z t.length k ≤ wall z S U a t := by
  obtain ⟨c,d,hr,hc,hd⟩ := hp.split_moves
  obtain ⟨p,q,i,j,hcut,hi,hj,he,he',hl⟩ := cut_flatten hr
  rw [endpoint_append] at hy
  have h₁ : Visit p S {a} i.length (score u) :=
    ⟨i,hi.isInfix,rfl,x,hx,a,rfl,u,he.symm ▸ hc,ha,le_rfl⟩
  have h₂ : Visit q {a} U j.length (score v) :=
    ⟨j,hj.isInfix,rfl,endpoint x u,ha,_,hy,v,he'.symm ▸ hd,rfl,le_rfl⟩
  unfold wall
  apply le_trans _ (mul_le_mul_right ((mul_le_mul' (h₁.weight z) (h₂.weight z)).trans
    (le_peak (PressureBlocks.free z S {a}) (PressureBlocks.free z {a} U) hcut)) _)
  rw [gain,gain,gain,← factor_add,← factor_add]
  apply factor_mono
  rw [score_append] at hk
  have h₃ : (i.length:ℝ)+j.length ≤ t.length+1 := by exact_mod_cast hl
  have h₄ : (k:ℝ) ≤ score u+score v := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_left h₄ hz,
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg hz speed_pos.le)]

theorem fixed_walls (hz : 0 ≤ z) (hs : S ⊆ Set.Icc a b) (t : Rows) :
    fixed z S U t ≤ entry t.length z S U (restrict (Finset.Icc a b) t.flatten) +
      (wall z S U a t + wall z S U b t) := by
  apply fixed_le
  rintro x hx y hy k ⟨p,hp,rfl,hk⟩
  rcases path_or_wall hp (hs hx).1 (hs hx).2 with h|⟨u,v,rfl,hh⟩
  · refine le_trans ?_ (le_add_of_nonneg_right zero_le)
    exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le _ (le_iSup_of_le hy
      (le_iSup_of_le k (le_iSup_of_le (show Leg _ _ _ _ from ⟨p,h,rfl,hk⟩) le_rfl)))))
  apply le_trans _ (le_add_of_nonneg_left zero_le)
  rcases hh with hh|hh
  · exact (wall_weight hz hp hx hy hk hh).trans (le_add_of_nonneg_right zero_le)
  exact (wall_weight hz hp hx hy hk hh).trans (le_add_of_nonneg_left zero_le)


theorem meanFixed_history (D : Box) (n : ℕ) (z : ℝ) (S U : Set ℤ) :
    meanFixed D n z S U = ∫⁻ r, entry n z S U r ∂historyLaw D n := by
  have h := flatten_ticks 1 n D
  rw [mul_one] at h
  rw [← h.lintegral_comp (f := entry n z S U) .of_discrete]
  apply lintegral_congr_ae
  filter_upwards [Witness.ticks_length (historyLaw D 1) n] with t ht
  change entry t.length z S U t.flatten = _
  rw [ht]

theorem meanFixed_restrict (h : D ⊆ E) (n : ℕ) (z : ℝ) (S U : Set ℤ) :
    meanFixed D n z S U = ∫⁻ r, entry n z S U (restrict D r.flatten) ∂law E n := by
  have he := flatten_ticks 1 n E
  rw [mul_one] at he
  rw [meanFixed_history,← restrict_historyLaw h,lintegral_map .of_discrete .of_discrete,
    ← he.lintegral_comp (f := fun r => entry n z S U (restrict D r)) .of_discrete]
  rfl

theorem meanFixed_mono (h : D ⊆ E) (n : ℕ) (z : ℝ) (S U : Set ℤ) :
    meanFixed D n z S U ≤ meanFixed E n z S U := by
  rw [meanFixed_restrict h]
  apply lintegral_mono_ae
  filter_upwards [Witness.ticks_length (historyLaw E 1) n] with t ht
  unfold entry
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun k => iSup_le fun hk => ?_
  rw [← ht]
  exact leg_fixed z hx hy (hk.mono (restrict_sublist _ _))

theorem mean_wall (D : Box) (n : ℕ) (z : ℝ) (S U : Set ℤ) (a : ℤ) :
    (∫⁻ r, wall z S U a r ∂law D n) ≤
      factor (z*speed)*(meanFree D n z S {a} * meanFree D n z {a} U) := by
  unfold wall meanFree
  rw [lintegral_const_mul _ Measurable.of_discrete]
  exact mul_le_mul_right (cut_product D n (free_rising _ _ _) (free_rising _ _ _)) _

theorem mean_walls (hz : 0 ≤ z) (hs : S ⊆ Set.Icc a b) (h : Finset.Icc a b ⊆ E) :
    meanFixed E n z S U ≤ meanFixed (Finset.Icc a b) n z S U +
      (factor (z*speed)*(meanFree E n z S {a} * meanFree E n z {a} U) +
       factor (z*speed)*(meanFree E n z S {b} * meanFree E n z {b} U)) := by
  rw [meanFixed_restrict h]
  apply le_trans (b := ∫⁻ r, entry n z S U (restrict (Finset.Icc a b) r.flatten) +
    (wall z S U a r + wall z S U b r) ∂law E n)
  · apply lintegral_mono_ae
    filter_upwards [Witness.ticks_length (historyLaw E 1) n] with t ht
    rw [← ht]
    exact fixed_walls hz hs t
  rw [lintegral_add_left Measurable.of_discrete,lintegral_add_left Measurable.of_discrete]
  exact add_le_add_right (add_le_add (mean_wall _ _ _ _ _ _) (mean_wall _ _ _ _ _ _)) _

end
end KPZ.Turns
