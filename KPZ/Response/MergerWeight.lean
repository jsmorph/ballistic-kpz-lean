module

public import KPZ.Response.RingUpdate
public import KPZ.Response.Coincidence

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks Intervals

namespace Experiment

/-- Occupation of z and z+1 immediately before the forced ring, followed by a common site. -/
def MergeAt (e : Experiment κ) (j z : ℤ) (p : Slices) : Prop :=
  e.A.Last z (before j p) ∧ e.B.Last (z+1) (before j p) ∧ e.Coincident (after j p)

def mergerTerm (e : Experiment κ) (j z : ℤ) : Slices → ℝ :=
  {p | e.MergeAt j z p}.indicator (fun _ => 1)

def Y (e : Experiment κ) (z : ℤ) (p : Slices) :=
  e.mergerTerm z z p + e.mergerTerm (z+1) z p

variable {e : Experiment κ} {j z w : ℤ} {p : Slices}

theorem mergeAt_measurable (e : Experiment κ) (j z : ℤ) : MeasurableSet {p | e.MergeAt j z p} :=
  ((e.A.last_measurable z).preimage (measurable_before j)).inter
    (((e.B.last_measurable _).preimage (measurable_before j)).inter
      (e.coincident_measurable.preimage (measurable_after j)))

@[fun_prop] theorem mergerTerm_measurable (e : Experiment κ) (j z : ℤ) :
    Measurable (e.mergerTerm j z) := measurable_const.indicator (e.mergeAt_measurable j z)

@[fun_prop] theorem Y_measurable (e : Experiment κ) (z : ℤ) : Measurable (e.Y z) :=
  (e.mergerTerm_measurable _ _).add (e.mergerTerm_measurable _ _)

theorem mergerTerm_nonneg (e : Experiment κ) (j z : ℤ) (p : Slices) :
    0 ≤ e.mergerTerm j z p :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) p

theorem Y_nonneg (e : Experiment κ) (z : ℤ) (p : Slices) : 0 ≤ e.Y z p :=
  add_nonneg (e.mergerTerm_nonneg _ _ _) (e.mergerTerm_nonneg _ _ _)

theorem Coincident.forward (hc : e.Coincident (before j p)) (h : Marked p) :
    e.Coincident (after j p) := by
  obtain ⟨x,hx,hy⟩ := hc
  obtain ⟨z,hz⟩ := lastLink_exists h j x
  exact ⟨z,hx.forward h hz,hy.forward h hz⟩

theorem MergeAt.unique (hz : e.MergeAt j z p) (hw : e.MergeAt j w p) : z = w :=
  hz.1.unique hw.1

theorem MergeAt.separate (hz : e.MergeAt j z p) : ¬ e.Coincident (before j p) := by
  rintro ⟨x,hx,hy⟩
  have := hz.1.unique hx
  have := hz.2.1.unique hy
  omega

theorem mergeAt_iff (he : e.Separated) (h : Marked p) (j : ℤ) :
    (e.MergeAt j j p ∨ e.MergeAt j (j-1) p) ↔
      e.Coincident (after j p) ∧ ¬ e.Coincident (before j p) := by
  constructor
  · rintro (hz|hz) <;> exact ⟨hz.2.2,hz.separate⟩
  rintro ⟨hc,hn⟩
  obtain ⟨x,hx⟩ := e.A.last_exists (h.before j)
  obtain ⟨y,hy⟩ := e.B.last_exists (h.before j)
  have hxy := lt_of_le_of_ne (hx.mono hy (h.before j) he.ordered)
    (fun h => hn ⟨y,h ▸ hx,hy⟩)
  obtain ⟨a,ha⟩ := lastLink_exists h j x
  obtain ⟨b,hb⟩ := lastLink_exists h j y
  obtain ⟨z,hz,hz'⟩ := hc
  have ea := (hx.forward h ha).unique hz
  have eb := (hy.forward h hb).unique hz'
  obtain ⟨k,hk,_⟩ := ha.1
  obtain ⟨l,hl,_⟩ := hb.1
  unfold Link at hk hl
  have ey : y = x+1 := by omega
  have hj : x = j ∨ x = j-1 := by omega
  have hm : e.MergeAt j x p := ⟨hx,ey ▸ hy,z,hz,hz'⟩
  rcases hj with ex|ex
  · exact Or.inl (show e.MergeAt j j p from ex ▸ hm)
  · exact Or.inr (by simpa [ex] using hm)

theorem jump_coincide (he : e.Separated) (h : Marked p) (j : ℤ) :
    jump e.coincide j p = e.mergerTerm j j p + e.mergerTerm j (j-1) p := by
  have hh := mergeAt_iff he h j
  have hf (ha : e.Coincident (before j p)) := ha.forward h
  have hu (a : e.MergeAt j j p) (b : e.MergeAt j (j-1) p) : False := by
    have := a.unique b
    omega
  simp only [jump,coincide,mergerTerm,Set.indicator,Set.mem_ofPred_eq]
  split_ifs <;> norm_num <;> tauto

theorem mergerTerm_summable (e : Experiment κ) (h : Marked p) (f : ℤ → ℤ) :
    Summable (fun z => e.mergerTerm (f z) z p) := by
  apply summable_of_hasFiniteSupport
  apply (e.A.arrive_finite h.legal.left).subset
  intro z hz hn
  apply hz
  apply Set.indicator_of_notMem
  intro hm
  exact hm.1.1.reached hn

theorem Y_summable (e : Experiment κ) (h : Marked p) : Summable (fun z => e.Y z p) :=
  (e.mergerTerm_summable h id).add (e.mergerTerm_summable h (· + 1))

theorem Y_total (he : e.Separated) (h : Marked p) :
    totalJump e.coincide p = ∑' z, e.Y z p := by
  have hL : Summable (fun z => e.mergerTerm z z p) := e.mergerTerm_summable h id
  have hR := e.mergerTerm_summable h (· + 1)
  have hR' : Summable (fun z => e.mergerTerm z (z-1) p) := by
    simpa [Function.comp_def,sub_eq_add_neg] using
      hR.comp_injective (Equiv.addRight (-1 : ℤ)).injective
  simp_rw [totalJump,jump_coincide he h,Y]
  rw [hL.tsum_add hR',hL.tsum_add hR]
  congr 1
  simpa [sub_eq_add_neg] using (Equiv.addRight (-1 : ℤ)).tsum_eq
    (fun z => e.mergerTerm (z+1) z p)

open scoped ENNReal

def weightMass (t : ℝ≥0) (F : ℤ → Slices → ℝ) :=
  ∫⁻ s in Set.Ioc (0:ℝ) t, ∫⁻ p, ∑' z, ENNReal.ofReal (F z p) ∂cutsLaw t s

theorem weightMass_eq (t : ℝ≥0) {F : ℤ → Slices → ℝ} (hF : ∀ z, Measurable (F z)) :
    weightMass t F = ∫⁻ p, ∑' z, ENNReal.ofReal (F z p) ∂law 0 t := by
  rw [time_law,Measure.lintegral_bind (measurable_cutsLaw _).aemeasurable
    (Measurable.tsum fun z => (hF z).ennreal_ofReal).aemeasurable]
  rfl

/-- The first merger identity (plc-Ysum). -/
theorem merger_sum (he : e.Separated) (t : ℝ≥0) :
    weightMass t e.Y = ENNReal.ofReal (e.merger t) := by
  obtain ⟨hi,hg⟩ := merger_eq he t
  have hn : 0 ≤ᵐ[law 0 t] totalJump e.coincide := by
    filter_upwards [marked t] with p h
    change 0 ≤ totalJump e.coincide p
    rw [Y_total he h]
    exact tsum_nonneg fun _ => e.Y_nonneg _ _
  rw [weightMass_eq _ e.Y_measurable,← hg,ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr_ae
  filter_upwards [marked t] with p h
  rw [Y_total he h,ENNReal.ofReal_tsum_of_nonneg (fun z => e.Y_nonneg z p) (e.Y_summable h)]

end Experiment

end Response

end
end KPZ
