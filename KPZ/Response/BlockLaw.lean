module

public import KPZ.Response.LocalForcing
public import KPZ.Response.FreeCut
public import KPZ.Intervals.Independent

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields

namespace Diameter

open Exposure Ramp
open scoped ENNReal

variable {a b t N : ℝ≥0} {n R : ℕ} {z : ℤ}

theorem eventual_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U : Set Ω} {V : Box → Set Ω} {p : ℝ} (h : ∀ᶠ B : Box in atTop, μ.real (V B) ≤ p)
    (he : ∀ᵐ x ∂μ, x ∈ U → ∀ᶠ B : Box in atTop, x ∈ V B) :
    μ.real U ≤ p := by
  let F (B : Box) := ⋂ C : Box, ⋂ (_ : B ≤ C), V C
  have hm : Monotone F := by
    intro B D h x hx
    exact Set.mem_iInter₂.mpr fun C hC => Set.mem_iInter₂.mp hx C (h.trans hC)
  have hU : U ≤ᵐ[μ] ⋃ B, F B := by
    filter_upwards [he] with x hx hu
    obtain ⟨B,hB⟩ := eventually_atTop.mp (hx hu)
    exact Set.mem_iUnion.mpr ⟨B,Set.mem_iInter₂.mpr hB⟩
  obtain ⟨_,hp⟩ := h.exists
  rw [← ENNReal.ofReal_le_ofReal_iff (measureReal_nonneg.trans hp),ofReal_measureReal]
  apply (measure_mono_ae hU).trans
  rw [hm.measure_iUnion]
  apply iSup_le
  intro B
  obtain ⟨C,hC,h₁⟩ := (h.and (eventually_ge_atTop B)).exists
  have hh := ENNReal.ofReal_le_ofReal hC
  rw [ofReal_measureReal] at hh
  exact (measure_mono (Set.iInter₂_subset C h₁)).trans hh

theorem three_clocks (ha : 0 < a) (hab : a < b) (hb : b ≤ N) :
    MeasurePreserving (fun ξ : Timeline => (ξ (0,a),ξ (a,b),ξ (b,N))) process
      ((clocks a).prod ((clocks (b-a)).prod (clocks (N-b)))) := by
  have h₁ := NNReal.coe_pos.mpr ha
  have h₂ := NNReal.coe_lt_coe.mpr hab
  have h₃ := NNReal.coe_le_coe.mpr hb
  have hu : Uses {(b:ℝ),(N:ℝ)} (fun ξ => ξ (b,N)) :=
    fun _ _ h => h _ (by simp) _ (by simp)
  have hq := future_joint h₂ (measurable_pi_apply _) hu (by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> linarith)
  rw [(clock_law _ _).map_eq] at hq
  have hv : Uses {(a:ℝ),(b:ℝ),(N:ℝ)} (fun ξ => (ξ (a,b),ξ (b,N))) :=
    fun _ _ h => Prod.ext (h _ (by simp) _ (by simp)) (h _ (by simp) _ (by simp))
  have hh := future_joint h₁ (by fun_prop) hv (by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl <;> linarith)
  rw [hq.map_eq] at hh
  simpa [duration,← NNReal.coe_sub hab.le,← NNReal.coe_sub hb] using hh

abbrev Triple := History × History × History

def three (B : Box) (a b N : ℝ≥0) (ξ : Timeline) : Triple :=
  (ξ (0,a) B,ξ (a,b) B,ξ (b,N) B)

theorem three_histories (ha : 0 < a) (hab : a < b) (hb : b ≤ N) (B : Box) :
    MeasurePreserving (three B a b N) process
      ((historyLaw B a).prod ((historyLaw B (b-a)).prod (historyLaw B (N-b)))) :=
  ((clocks_in _ B).prod ((clocks_in _ B).prod (clocks_in _ B))).comp (three_clocks ha hab hb)

open scoped Witness in
theorem joined_law (B : Box) (t : ℝ≥0) (n : ℕ) :
    MeasurePreserving joined (law B t n) (historyLaw B (n*t)) :=
  (flatten_ticks t n B).comp (Witness.ofFn_ticks _ _)

theorem triple_bound (B : Box) (a t b : ℝ≥0) {P : Set Triple} {p : ℝ}
    (h : ∀ x y : History, (historyLaw B t).real {s | (x,s,y) ∈ P} ≤ p) :
    ((historyLaw B a).prod ((historyLaw B t).prod (historyLaw B b))).real P ≤ p := by
  rw [← ENNReal.ofReal_le_ofReal_iff (measureReal_nonneg.trans (h [] [])),
    ofReal_measureReal,Measure.prod_apply (Set.to_countable _).measurableSet]
  apply le_trans _ (show (∫⁻ _x, ENNReal.ofReal p ∂historyLaw B a) ≤ ENNReal.ofReal p by simp)
  apply lintegral_mono
  intro x
  dsimp only
  rw [Measure.prod_apply_symm (Set.to_countable _).measurableSet]
  apply le_trans _ (show (∫⁻ _y, ENNReal.ofReal p ∂historyLaw B b) ≤ ENNReal.ofReal p by simp)
  apply lintegral_mono
  intro y
  have hh := ENNReal.ofReal_le_ofReal (h x y)
  rw [ofReal_measureReal] at hh
  exact hh

def through (r : Triple) (A : ℝ) (x : ℤ) (w : List Move) : Prop :=
  Path r.2.1 x w ∧ ∃ u v, Path r.1 0 u ∧ endpoint 0 u = x ∧
    Path r.2.2 (endpoint x w) v ∧
      (best (r.1 ++ r.2.1 ++ r.2.2) 0:ℝ) ≤ score (u++w++v) + A/2

def divided (B : Box) (t : ℝ≥0) (n : ℕ) (z : ℤ) (R : ℕ) :=
  {r : Triple | (∃ x w, through r (beta t) x w ∧ inside (window z R) x w ∧
    (n:ℝ)*(speed*t-beta t) ≤ score w) ∧
    ∃ y v, through r (beta t) y v ∧ inside (B \ window z (2*R)) y v}

theorem divided_bound (ha : 0 < a) (hab : a < b) (hb : b ≤ N)
    (ht : b-a = n*t) (B : Box) {p : ℝ}
    (h : ∀ e : Ramp.Exterior, (law B t n).real (e.separated B t n z R) ≤ p) :
    process.real {ξ | three B a b N ξ ∈ divided B t n z R} ≤ p := by
  change process.real (three B a b N ⁻¹' divided B t n z R) ≤ p
  rw [(three_histories ha hab hb B).measureReal_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet,ht]
  apply triple_bound
  intro x y
  rw [← (joined_law B t n).measureReal_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  exact h ⟨0,x,y⟩

end Diameter

end Response

end
end KPZ
