module

public import KPZ.MeshLift
public import KPZ.Road.Bridge
public import KPZ.Road.Arrival

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Real
open scoped Witness

variable {n m r Λ : ℕ} {x : ℤ}

theorem endpoint_bound {ω : Slice} (hc : Consistent ω)
    (hx : x.natAbs ≤ r+1) {w : List Move} (hw : Path (ω (KPZ.window 0 r)) x w) :
    (endpoint x w).natAbs ≤ r+1 := by
  by_cases he : w = []
  · subst w
    exact hx
  obtain ⟨y,hy,hr⟩ := hw.last_ring he
  have h : y ∈ KPZ.window 0 r := by
    rw [← hc _ _ (Finset.Subset.refl (KPZ.window 0 r))] at hr
    simpa using (List.mem_filter.mp hr).2
  rw [mem_window,sub_zero] at h
  rw [mem_window] at hy
  omega

theorem lift_confined (Λ : ℕ) {ω : Fin n → Slice} (hc : ∀ i, Consistent (ω i))
    (hl : ∀ a ∈ slices ω (KPZ.window 0 r), a.length ≤ 1) (hx : x.natAbs ≤ r+1)
    {w : List Move} (hw : Path (collapse ω (KPZ.window 0 r)) x w) :
    ∃ u : Word n, x + offset u = endpoint x w ∧ Confined (r+1) x u ∧
      (score w:ℝ) ≤ reward Λ (layers ω) x u := by
  induction n generalizing x w with
  | zero =>
    simp [collapse,slices] at hw
    cases hw
    exact ⟨Fin.elim0,by simp [endpoint],by intro i hi; simp [show i = 0 by omega,hx],
      by simp [score]⟩
  | succ n ih =>
    have he : slices ω (KPZ.window 0 r) =
        ω 0 (KPZ.window 0 r) :: slices (Fin.tail ω) (KPZ.window 0 r) := by
      simp [slices,List.ofFn_succ,Fin.tail]
    rw [he,List.forall_mem_cons] at hl
    rw [collapse,he,List.flatten_cons] at hw
    obtain ⟨v,w,rfl,hv,hw⟩ := hw.split
    obtain ⟨a,ha,hs⟩ := one_move Λ (hc 0) hl.1 hv
    obtain ⟨u,hu,ht,hr⟩ := ih (ω := Fin.tail ω) (fun j => hc j.succ) hl.2
      (endpoint_bound (hc 0) hx hv) hw
    refine ⟨Fin.cons a u,?_,Confined.cons hx (ha.symm ▸ ht),?_⟩
    · rw [offset_succ,Fin.cons_zero,Fin.tail_cons,← add_assoc,← dest_zero,ha,hu,endpoint_append]
    rw [reward_succ,Fin.cons_zero,Fin.tail_cons,ha,score_append,Nat.cast_add]
    exact add_le_add hs hr

theorem bridge_of_reaches (Λ : ℕ) {ω : Fin n → Slice} (hc : ∀ i, Consistent (ω i))
    (hl : ∀ a ∈ slices ω (KPZ.window 0 r), a.length ≤ 1) {d : ℝ}
    (hw : Short.reaches 0 x d (slices ω (KPZ.window 0 r)).flatten) :
    d ≤ bridgeGain Λ (layers ω) (r+1) x := by
  obtain ⟨k,⟨w,hp,he,hs⟩,h⟩ := hw
  obtain ⟨u,hu,ht,hr⟩ := lift_confined Λ hc hl (by simp) hp
  rw [zero_add] at hu
  exact h.trans ((Nat.cast_le.mpr hs).trans (hr.trans (reward_le_bridge Λ _ (hu.trans he) ht)))

theorem refine_bridge (hΛ : 0 < Λ) (m r : ℕ) (x : ℤ) (d : ℝ) :
    (historyLaw (KPZ.window 0 r) m).real {a | Short.reaches 0 x d a} ≤
      (law Λ (m*Λ^10)).real {z | d ≤ bridgeGain Λ z (r+1) x} +
        m*(2*r+1:ℝ)^2 / (Λ:ℝ)^10 := by
  let E := {a | Short.reaches 0 x d a}
  have h := Witness.refine_bound (KPZ.window 0 r) m (Λ^10) (by positivity) E
  rw [Nat.cast_pow,Nat.cast_pow,window_card] at h
  push_cast at h
  apply h.trans
  apply add_le_add_left
  have hm : MeasurableSet {z : Block (m*Λ^10) | d ≤ bridgeGain Λ z (r+1) x} :=
    measurableSet_le measurable_const (measurable_bridge Λ _ _ x)
  rw [← (grid_slices ((Λ:ℝ≥0)^10)⁻¹ (m*Λ^10) (KPZ.window 0 r)).measureReal_preimage
      (s := {rs | (∀ a ∈ rs, a.length ≤ 1) ∧ rs.flatten ∈ E})
      MeasurableSet.of_discrete.nullMeasurableSet,
    ← (Penalty.bits_law Λ (m*Λ^10)).measureReal_preimage hm.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [grid_consistent (tau Λ) (m*Λ^10)] with ω hc
  intro hw
  exact bridge_of_reaches Λ hc hw.1 hw.2

theorem bridge_failure (hΛ : 0 < Λ) {d p : ℝ}
    (hp : (historyLaw (KPZ.window 0 (10*m)) m).real {a | ¬Short.reaches 0 x d a} ≤ p) :
    (law Λ (m*Λ^10)).real {z | bridgeGain Λ z (10*m+1) x < d} ≤
      p + m*(20*m+1:ℝ)^2 / (Λ:ℝ)^10 := by
  have hf := refine_bridge hΛ m (10*m) x d
  rw [show 2*(↑(10*m):ℝ) = 20*m by push_cast; ring] at hf
  have hm : MeasurableSet {z : Block (m*Λ^10) | d ≤ bridgeGain Λ z (10*m+1) x} :=
    measurableSet_le measurable_const (measurable_bridge Λ _ _ x)
  rw [show {z : Block (m*Λ^10) | bridgeGain Λ z (10*m+1) x < d} =
      {z | d ≤ bridgeGain Λ z (10*m+1) x}ᶜ by ext; simp,probReal_compl_eq_one_sub hm]
  rw [show {a | ¬Short.reaches 0 x d a} = {a | Short.reaches 0 x d a}ᶜ by rfl,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hp
  linarith

end
end KPZ.Road
