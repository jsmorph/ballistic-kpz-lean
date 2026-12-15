module

public import KPZ.MarkedRows.Budget
public import KPZ.MarkedRows.Theorem

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered Real

variable {n : ℕ} {s : ℝ≥0} {ω : Sample n} {x : ℕ → ℤ} {R : Fin n → ℝ}
  {C D p A : ℝ} {Y : ℤ → Slice → ℝ}

open ProbabilityTheory

theorem marks_bound (hA : 1 ≤ A) (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ s : ℝ≥0, ∀ n : ℕ, ∀ Y : ℤ → Slice → ℝ,
      (∀ z, Measurable (Y z)) → (∀ z ω, 0 ≤ Y z ω) →
      (∀ z, ∀ u : ℝ, 1 ≤ u → (clocks s).real {ω | u < Y z ω} ≤ A*exp (-u)) →
      ∃ Z : Sample n → ℝ, Integrable Z (grid s n) ∧ (∫ ω, Z ω ∂grid s n) ≤ L*n ∧
        ∀ᵐ ω ∂grid s n, ∀ z : ℕ → ℤ, z 0 = 0 →
          (∑ i : Fin n, Y (z i.val) (ω i)^p) ≤ Z ω + ε*variation n z := by
  obtain ⟨L,hL,h⟩ := sparse hA hp hε
  refine ⟨L,hL,fun s n Y hY h₀ hb => ?_⟩
  let V (i : Fin n) (z : ℤ) (ω : Sample n) := Y z (ω i)
  have hm (i z) : Measurable (V i z) := (hY z).comp (measurable_pi_apply i)
  have ht (i z) (u : ℝ) (hu : 1 ≤ u) :
      (grid s n).real {ω | u < V i z ω} ≤ A*exp (-u) :=
    ((grid_eval s i).measureReal_preimage
      (measurableSet_lt measurable_const (hY z)).nullMeasurableSet).trans_le
      (hb z u hu)
  have hi : iIndepFun (fun i ω z => V i z ω) (grid s n) :=
    iIndepFun_pi (μ := fun _ : Fin n => clocks s) (X := fun _ ν z => Y z ν)
      (fun _ => (measurable_pi_iff.mpr hY).aemeasurable)
  obtain ⟨Z,_,hj,hk,hs⟩ := h (grid s n) V hm (fun _ _ _ => h₀ _ _) ht hi
  exact ⟨Z,hj,hk,hs⟩

theorem selected :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ n : ℕ, 1 ≤ n →
      ∃ (x : Sample n → ℕ → ℤ) (R : Fin n → Sample n → ℝ),
        Measurable x ∧ (∀ i, Measurable (R i)) ∧ (∀ i ω, 1 ≤ R i ω) ∧
        (∀ i, Integrable (R i) (grid s n)) ∧
        (∑ i, ∫ ω, R i ω ∂grid s n) ≤ C*n ∧
        ∀ᵐ ω ∂grid s n, Chosen s ω (x ω) (fun i => R i ω) := by
  obtain ⟨C,D,p,A,hC,hD,hp,hA,h⟩ := marks
  obtain ⟨K,hK,hk⟩ := total_mean
  obtain ⟨L,hL,hl⟩ := marks_bound hA hp (toll_pos hC D)
  have hc := zero_lt_one.trans_le hC
  have hd := zero_lt_one.trans_le hD
  refine ⟨2*(1+C+(C+D)*K+(C^2+D^2)*L),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,(spatialWidth_tendsto beta_growth).eventually
    (eventually_ge_atTop 2)] with s ⟨Y,hY⟩ hs hs' n hn
  obtain ⟨Z,hZ,hZ',hz⟩ := hl s n Y hY.measurable hY.nonneg hY.bound
  obtain ⟨X,hX,hx⟩ := starts s n
  let R (i : Fin n) (ω : Sample n) := radii s C D p Y (X ω) ω i
  have hm (i : Fin n) : Measurable (R i) := radii_measurable hX hY i
  have hr (i : Fin n) (ω : Sample n) : 1 ≤ R i ω := radii_one _ _ _ _ _ _ _ _
  have he : ∀ᵐ ω ∂grid s n, ∀ i y, FiniteDepth (ω i) y :=
    ae_all_iff.mpr fun i => (grid_eval s i).quasiMeasurePreserving.ae (finite_depth s)
  have hy : ∀ᵐ ω ∂grid s n, ∀ i, Protected s C D p Y (ω i) :=
    ae_all_iff.mpr fun i => (grid_eval s i).quasiMeasurePreserving.ae hY.protects
  have ht : ∀ᵐ ω ∂grid s n, Chosen s ω (X ω) (fun i => R i ω) ∧
      (∑ i, R i ω) ≤ budget s C D Z ω := by
    filter_upwards [hx,hz,he,hy] with ω ⟨P,hP,hx⟩ hz he hy
    obtain ⟨ht,hu⟩ := chosen hC hD hP hx he hy
    have hv := hz (fun j => X ω j / size s) (by simp [ht.start])
    exact ⟨ht,absorb hC hs' ht hu hv⟩
  obtain ⟨hi,hj⟩ := hk s hs n hn
  obtain ⟨hb,hb'⟩ := budget_mean hC hD hi hj hZ hZ'
  obtain ⟨hf,hg⟩ := use_budget hm hr hb hb' (ht.mono fun _ h => h.2)
  exact ⟨X,R,hX,hm,hr,hf,hg,ht.mono fun _ h => h.1⟩

end
end KPZ.MarkedRows
