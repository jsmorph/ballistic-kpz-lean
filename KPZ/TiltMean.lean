module

public import KPZ.TiltReflection
public import KPZ.Speed
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace KPZ

open MeasureTheory Real Filter Topology
open scoped NNReal ENNReal
noncomputable section

def tiltMean (p : ℝ) (t : ℝ≥0) := ∫ ω, tilted p 0 ω ∂clocks t

def tiltSpeed (p : ℝ) := ⨆ t : ℝ≥0, tiltMean p t / (t : ℝ)

theorem tiltBest_shift (p : ℝ) (r : History) (x y : ℤ) :
    tiltBest p (r.map (Equiv.addRight y).symm) x = tiltBest p r (x+y) := by
  have h (r : History) (x y : ℤ) :
      tiltBest p r x ≤ tiltBest p (r.map (Equiv.addRight y)) (x+y) := by
    obtain ⟨w,hw,e⟩ := tiltBest_attained p r x
    exact e.le.trans ((hw.shift y).le_tiltBest p)
  apply le_antisymm
  · simpa using h (r.map (Equiv.addRight y).symm) x y
  · simpa using h r (x+y) (-y)

theorem tilted_shift (p : ℝ) (ω : Slice) (x y : ℤ) :
    tilted p x (relabel (Equiv.addRight y) ω) = tilted p (x+y) ω := by
  unfold tilted relabel
  simp_rw [tiltBest_shift]
  exact (boxes (Equiv.addRight y)).iSup_comp (g := fun B => tiltBest p (ω B) (x+y))

theorem tiltMean_eq (p : ℝ) (t : ℝ≥0) (x : ℤ) :
    ∫ ω, tilted p x ω ∂clocks t = tiltMean p t := by
  have h := integral_preserving (relabel_clocks (Equiv.addRight x) t) (measurable_tilted p 0)
  simpa [tilted_shift,tiltMean] using h

theorem continue_tilted (p : ℝ) {ω η : Slice} {x : ℤ} {w : List Move} {B : Box}
    (h : Path (ω B) x w) (hω : Consistent ω) (hη : Consistent η)
    (hd : FiniteDepth η (endpoint x w)) (hj : FiniteDepth (join (ω,η)) x) :
    tiltScore p w + tilted p (endpoint x w) η ≤ tilted p x (join (ω,η)) := by
  obtain ⟨A,q,hq,eq⟩ := hd.tilted_attained hη p
  obtain ⟨u,pu,eu,su,_⟩ := h.insert (hω.sublist (show B ⊆ B ∪ A from Finset.subset_union_left))
  obtain ⟨v,pv,ev,sv,_⟩ := hq.insert (hη.sublist (show A ⊆ B ∪ A from Finset.subset_union_right))
  rw [← eu] at pv
  apply le_trans _ (hj.le_tilted p (B ∪ A))
  apply le_trans _ ((pu.append pv).le_tiltBest p)
  simp only [endpoint_disp,add_right_inj] at eu ev
  rw [tiltScore_append,eq]
  unfold tiltScore
  rw [ev,eu]
  exact add_le_add (add_le_add (Nat.cast_le.mpr su) le_rfl)
    (add_le_add (Nat.cast_le.mpr sv) le_rfl)

theorem tiltMean_superadditive (p : ℝ) (s t : ℝ≥0) :
    tiltMean p s + tiltMean p t ≤ tiltMean p (s+t) := by
  have hi : Integrable (fun v => tilted p 0 (join v)) ((clocks s).prod (clocks t)) :=
    (join_clocks s t).integrable_comp_of_integrable (tilted_integrable _ _ _)
  have hj := (join_clocks s t).quasiMeasurePreserving.ae (finite_depth (s+t))
  calc
    _ = ∫ ω, tilted p 0 ω + tiltMean p t ∂clocks s := by
      rw [integral_add (tilted_integrable _ _ _) (integrable_const _),integral_const,
        probReal_univ,one_smul]
      rfl
    _ ≤ ∫ ω, ∫ η, tilted p 0 (join (ω,η)) ∂clocks t ∂clocks s := by
      apply integral_mono_ae ((tilted_integrable _ _ _).add (integrable_const _)) hi.integral_prod_left
      filter_upwards [clocks_consistent s,finite_depth s,Measure.ae_ae_of_ae_prod hj,hi.prod_right_ae]
        with ω hω hd hjoin hi'
      obtain ⟨B,w,hw,e⟩ := (hd 0).tilted_attained hω p
      calc
        _ = ∫ η, tiltScore p w + tilted p (endpoint 0 w) η ∂clocks t := by
          rw [integral_add (integrable_const _) (tilted_integrable _ _ _),integral_const,
            probReal_univ,one_smul,tiltMean_eq]
          exact congrArg (· + tiltMean p t) e
        _ ≤ _ := by
          apply integral_mono_ae ((integrable_const _).add (tilted_integrable _ _ _)) hi'
          filter_upwards [clocks_consistent t,finite_depth t,hjoin] with η hη he h
          exact continue_tilted p hw hω hη (he _) (h 0)
    _ = _ := by
      rw [← integral_prod _ hi]
      exact integral_preserving (join_clocks s t) (measurable_tilted p 0)

theorem tiltMean_jensen (p : ℝ) (t : ℝ≥0) {z : ℝ} (hz : 0 ≤ z) :
    exp (z * tiltMean p t) ≤ ∫ ω, exp (z * tilted p 0 ω) ∂clocks t := by
  have h := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) ((tilted_integrable p 0 t).const_mul z)
    (tilted_exp_integrable p 0 t hz)
  rw [integral_const_mul] at h
  exact h

theorem tiltMean_nonneg (p : ℝ) (t : ℝ≥0) : 0 ≤ tiltMean p t := by
  apply integral_nonneg_of_ae
  filter_upwards [finite_depth t] with ω hd
  exact (hd 0).tilted_nonneg p

theorem tiltMean_upper (p : ℝ) (t : ℝ≥0) : tiltMean p t ≤ branching (1+|p|) * t := by
  have h := tilted_integral_bound p 0 t zero_le_one
  rw [← ofReal_integral_eq_lintegral_ofReal (tilted_exp_integrable p 0 t zero_le_one)
    (Eventually.of_forall fun _ => (exp_pos _).le),ENNReal.ofReal_le_ofReal_iff (exp_pos _).le] at h
  have hv := exp_le_exp.mp ((tiltMean_jensen p t zero_le_one).trans h)
  rw [one_mul,one_mul] at hv
  exact hv

theorem tilt_ratio_bound (p : ℝ) (t : ℝ≥0) :
    tiltMean p t / (t : ℝ) ≤ branching (1+|p|) := by
  have hv := tiltMean_upper p t
  rcases t.coe_nonneg.eq_or_lt with he|he
  · rw [← he,div_zero]; unfold branching; positivity
  exact (div_le_iff₀ he).mpr hv

theorem tilt_limit (p : ℝ) :
    Tendsto (fun t : ℝ≥0 => tiltMean p t / (t : ℝ)) atTop (𝓝 (tiltSpeed p)) :=
  super_rate (tiltMean_nonneg p) (tiltMean_superadditive p) (tilt_ratio_bound p)

theorem tiltMean_le (p : ℝ) (t : ℝ≥0) : tiltMean p t ≤ tiltSpeed p * t := by
  rcases t.coe_nonneg.eq_or_lt with he|he
  · simpa [← he] using tiltMean_upper p t
  apply (div_le_iff₀ he).mp
  exact le_ciSup ⟨branching (1+|p|),by rintro _ ⟨s,rfl⟩; exact tilt_ratio_bound p s⟩ t

end
end KPZ
