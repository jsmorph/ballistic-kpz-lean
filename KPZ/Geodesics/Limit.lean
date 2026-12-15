module

public import KPZ.Geodesics.Decay

@[expose] public section

namespace KPZ.Geodesics

open MeasureTheory Filter Set Topology
open KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

open Real Intrinsic Intervals Calibration Fields
open Comparison Comparison.Endpoint Comparison.Shape Comparison.Motion

variable {W A : ℕ → ℝ} {k l : ℕ → ℕ} {ν : FieldLaw} {F : Passage}
  {D B C p G M R L r x y z s t u a b c d : ℝ} {N T J : ℝ≥0}
  {i j m o : ℤ} {n : ℕ} {ρ : Timeline}
  {K : ℕ} {w α : ℝ}
  {ι : Type*} {l₀ : Filter ι} {X : ι → Model K B R C p r L}
  {a₀ d₀ u₀ v₀ w₀ : ℤ} {Z : ℤ → ℤ}
  {v : ℝ} {Y : Model K B R C p r L}
  {γ : ℝ → ℝ}

def TraceLimit (l₀ : Filter ι) (X : ι → Model K B R C p r L) (s t x y : ℝ) (γ : ℝ → ℝ) :=
  ∀ u ∈ Icc s t, Tendsto (fun j => trace (X j) s t x y u) l₀ (𝓝 (γ u))

theorem trace_limit {f : Ultrafilter ι} (h : Approaches (f : Filter ι) X F) (hB : 1 ≤ B)
    (hR : 1 ≤ R) (hi : Interior K s t x y) :
    ∃ γ : ℝ → ℝ, TraceLimit (f : Filter ι) X s t x y γ := by
  let M := R*(K*B)
  have hex (u : ℝ) : ∃ z : ℝ, u ∈ Icc s t →
      Tendsto (fun j => trace (X j) s t x y u) (f : Filter ι) (𝓝 z) := by
    by_cases hu : u ∈ Icc s t
    · let Z j := trace (X j) s t x y u
      have hh : ((f.map Z : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc (-M) M) := by
        rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
        filter_upwards [h.optimal hB hi] with j hj
        exact abs_le.mp (hj.location hR hi.size hu)
      obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds _ hh
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (hu h).elim⟩
  choose γ hγ using hex
  exact ⟨γ,hγ⟩

theorem TraceLimit.modulus [l₀.NeBot] (hγ : TraceLimit l₀ X s t x y γ)
    (h : Approaches l₀ X F) (hB : 1 ≤ B) (hC : 1 ≤ C) (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hi : Interior K s t x y) :
    ∃ D α : ℝ, 0 < D ∧ 0 < α ∧ ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, u < v → v-u < 1 →
      |γ v-γ u| ≤ D*(v-u)^α := by
  obtain ⟨D,α,hD,hα,hmod⟩ := spatial_modulus (R := R) (L := L) hi.size hB hC hp hr
  refine ⟨D,α,hD,hα,?_⟩
  intro u hu v hv huv h₁
  have h₂ := (h.stamp v).sub (h.stamp u)
  apply le_of_tendsto_of_tendsto ((hγ v hv).sub (hγ u hu)).abs
    ((h₂.rpow_const (Or.inr hα.le)).const_mul D)
  filter_upwards [h.optimal hB hi,h.ordered huv,h₂.eventually (gt_mem_nhds h₁)] with i h₃ h₄ h₅
  have ht : 1 ≤ duration ((X i).time u) ((X i).time v) := by
    rw [← NNReal.coe_le_coe,NNReal.coe_one,span (Int.cast_le.mpr h₄.le)]
    exact_mod_cast (show 1 ≤ (X i).time v-(X i).time u by omega)
  have hv' : duration ((X i).time u) ((X i).time v) ≤ (X i).n := by
    rw [← NNReal.coe_le_coe,NNReal.coe_natCast,← div_le_one (X i).positive,
      (X i).duration_ratio h₄]
    exact h₅.le
  have h₆ := hmod (X i) _ ht hv' _ (h₃.motion hr hu.1 hv.2 h₄)
  rw [(X i).duration_ratio h₄] at h₆
  unfold trace Model.position
  rw [← sub_div,abs_div,abs_of_pos (X i).law.width]
  exact h₆

theorem continuous_of_modulus (hα : 0 < α)
    (h : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, u < v → v-u < 1 → |γ v-γ u| ≤ D*(v-u)^α) :
    ContinuousOn γ (Icc s t) := by
  intro u hu
  have h₀ : Tendsto (fun v => |v-u|) (𝓝[Icc s t] u) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Icc s t) (a := u))).sub
      (tendsto_const_nhds (x := u))).abs
  have h₁ := (h₀.rpow_const (Or.inr hα.le)).const_mul D
  rw [Real.zero_rpow hα.ne',mul_zero] at h₁
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h₁
  filter_upwards [self_mem_nhdsWithin,h₀.eventually (gt_mem_nhds zero_lt_one)] with v hv he
  rw [Real.dist_eq]
  rcases lt_trichotomy u v with h₂|rfl|h₂
  · rw [abs_of_pos (sub_pos.mpr h₂)] at he ⊢
    exact h _ hu _ hv h₂ he
  · simp [Real.zero_rpow hα.ne']
  rw [abs_sub_comm v u,abs_of_pos (sub_pos.mpr h₂)] at he ⊢
  rw [abs_sub_comm]
  exact h _ hv _ hu h₂ he

end
end KPZ.Geodesics
