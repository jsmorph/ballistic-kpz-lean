module

public import KPZ.MarkedRows.Radius
public import KPZ.MarkedRows.First

@[expose] public section

namespace KPZ.MarkedRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Calibration Barrier Fields Centered Real

variable {n : ℕ} {s : ℝ≥0} {ω : Sample n} {x : ℕ → ℤ} {R : Fin n → ℝ}
  {C D p A : ℝ} {Y : ℤ → Slice → ℝ}

def Protected (s : ℝ≥0) (C D p : ℝ) (Y : ℤ → Slice → ℝ) (ω : Slice) :=
  ∀ x y : ℤ, passageScore x y ω ≠ ⊥ →
    let u := Y (x/size s) ω
    let q := Q0 s x y ω / beta s
    radius C D p u q = rate C D p u q ∧ FitsLeg s ω x y (radius C D p u q)

structure Marks (s : ℝ≥0) (C D p A : ℝ) (Y : ℤ → Slice → ℝ) : Prop where
  measurable : ∀ z, Measurable (Y z)
  nonneg : ∀ z ω, 0 ≤ Y z ω
  bound : ∀ z, ∀ u : ℝ, 1 ≤ u → (clocks s).real {ω | u < Y z ω} ≤ A*exp (-u)
  protects : ∀ᵐ ω ∂clocks s, Protected s C D p Y ω

theorem shifted_marks {F : Slice → ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hp : 1 ≤ p)
    (hs : 2 ≤ spatialWidth s) (hm : Measurable F) (hn : ∀ ω, 0 ≤ F ω)
    (ht : ∀ u : ℝ, 1 ≤ u → (clocks s).real {ω | u < F ω} ≤ A*exp (-u))
    (hf : ∀ᵐ ω ∂clocks s, 1 ≤ F ω ∧ Range.Bounded s C p (F ω) ω ∧ Lower s 1 D (F ω) ω) :
    ∃ Y, Marks s C D p A Y := by
  let T (z : ℤ) := relabel (Equiv.addRight (size s*z))
  have hl (z) : MeasurePreserving (T z) (clocks s) (clocks s) := relabel_clocks _ _
  refine ⟨fun z => F ∘ T z,fun z => hm.comp (hl z).measurable,fun _ _ => hn _,
    fun z u hu => ?_,?_⟩
  · exact ((hl z).measureReal_preimage
      (measurableSet_lt measurable_const hm).nullMeasurableSet).trans_le (ht u hu)
  have hg : ∀ᵐ ω ∂clocks s, ∀ z, (1 ≤ F (T z ω) ∧ Range.Bounded s C p (F (T z ω)) (T z ω) ∧
      Lower s 1 D (F (T z ω)) (T z ω)) ∧ Consistent (T z ω) ∧ ∀ j, FiniteDepth (T z ω) j :=
    ae_all_iff.mpr fun z => (hl z).quasiMeasurePreserving.ae
      (hf.and ((clocks_consistent s).and (finite_depth s)))
  filter_upwards [hg] with ω h x y hr
  let a := size s*(x/size s)
  let ν := relabel (Equiv.addRight a) ω
  have hy : passageScore (x-a) (y-a) ν ≠ ⊥ := by
    rwa [show passageScore (x-a) (y-a) ν = passageScore x y ω by
      unfold ν; rw [score_shift,sub_add_cancel,sub_add_cancel]]
  obtain ⟨⟨h₀,hb,hh⟩,hc,hd⟩ := h (x/size s)
  have hv := fits_of_bounded (y := y-a) hC hD hp h₀ hb hh hc hd (bin_near hs x) hy
  have he : Q0 s (x-a) (y-a) ν = Q0 s x y ω := by
    unfold ν; rw [Q0_shift,sub_add_cancel,sub_add_cancel]
  change radius C D p (F ν) _ = _ ∧ FitsLeg s ω x y _
  rw [← he]
  exact ⟨hv.1,hv.2.translate⟩

theorem marks :
    ∃ C D p A : ℝ, 1 ≤ C ∧ 1 ≤ D ∧ 1 ≤ p ∧ 1 ≤ A ∧
      ∀ᶠ s : ℝ≥0 in atTop, ∃ Y, Marks s C D p A Y := by
  obtain ⟨C,p,hC,hp,h⟩ := Range.bounded
  obtain ⟨R⟩ := regime_exists
  obtain ⟨D,hD,g⟩ := R.lower
  have h₁ : 1 ≤ C+14 := by linarith
  refine ⟨C,D,p,(C+14)*exp 1,hC,hD,hp,
    one_le_mul_of_one_le_of_one_le h₁ (one_le_exp_iff.mpr zero_le_one),?_⟩
  filter_upwards [g,eventually_ge_atTop 1,(spatialWidth_tendsto beta_growth).eventually
    (eventually_ge_atTop 2)] with s hg hs hs'
  let P (u : ℝ) (ω : Slice) := Range.Bounded s C p u ω ∧ Lower s 1 D u ω
  have ht (u : ℝ) (hu : 1 ≤ u) : (clocks s).real {ω | ¬ P u ω} ≤ (C+14)*exp (-u) := by
    rw [add_mul]
    exact (h s hs u hu).and (by simpa only [Comparison.Endpoint.Except,mul_one] using hg 1 u le_rfl hu)
  obtain ⟨F,hm,hn,ht',hf⟩ := mark (zero_le_one.trans h₁) P (fun u =>
    (Range.measurable_Bounded s C p u).inter (measurable_lower s 1 D u)) ht
  exact shifted_marks hC hD hp hs' hm hn ht' hf

end
end KPZ.MarkedRows
