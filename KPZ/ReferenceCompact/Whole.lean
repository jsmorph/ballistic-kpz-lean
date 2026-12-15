module

public import KPZ.ReferenceCompact.Support

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}
variable {ι : Type*} {ℓ : Filter ι} {N : ι → ℕ} {Z : ι → Environment}
  {qx : R4up} {V : ι → Vertex} {t₀ t₁ t₂ : ℝ}
variable {γ : ProbabilityMeasure Draw}

def whole (n : ℕ) (v : Vertex) (z : Environment) :=
  (value v z + entry v.2.1 v.1 z)/(2*n)

@[fun_prop] theorem continuous_whole (n : ℕ) (v : Vertex) :
    Continuous (whole n v) := by
  unfold whole value entry
  fun_prop

theorem Joint.entry_small (h : Joint κ Q γ) (v : ℕ → Vertex) :
    ∀ᵐ w ∂(γ : Measure Draw), Tendsto
      (fun n : ℕ => entry (v n).2.1 (v n).1 (w.1 n)/(2*n)) atTop (𝓝 0) := by
  let X (n : ℕ) (w : Draw) := entry (v n).2.1 (v n).1 (w.1 n)
  have he (m : ℕ) : ∀ᵐ w ∂(γ : Measure Draw), ∀ᶠ n : ℕ in atTop,
      |X n w| ≤ 2*(1/((m:ℝ)+1)*n) := by
    let c : ℝ := 1/(m+1:ℝ)
    have hc : 0 < c := by unfold c;positivity
    let E (n : ℕ) := {w | ¬ |X n w| ≤ 2*(c*n)}
    have hb (n : ℕ) : (γ : Measure Draw) (E n) ≤ ENNReal.ofReal (2*exp (-c)^n) := by
      rw [← Real.exp_nat_mul,show (n:ℝ)* -c = -(c*n) by ring]
      have hh : (γ : Measure Draw).real (E n) ≤ 2*exp (-(c*n)) :=
        (entry_bound _ _ (c*n)).pull (h.lattice n)
      simpa only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        ENNReal.ofReal_le_ofReal hh
    have hs := (summable_geometric_of_lt_one (exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).mul_left 2
    have hu : ∑' n, (γ : Measure Draw) (E n) ≠ ∞ :=
      ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum hb)
    simpa only [E,mem_ofPred_eq,not_not] using ae_eventually_notMem hu
  filter_upwards [ae_all_iff.mpr he] with w hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε).exists
  filter_upwards [hw m,eventually_gt_atTop 0] with n hn hp
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)*n)]
  apply lt_of_le_of_lt _ hm
  rw [div_le_iff₀ (by positivity),show 1/((m:ℝ)+1)*(2*n) = 2*(1/((m:ℝ)+1)*n) by ring]
  exact hn

theorem Joint.whole_limit (h : Joint κ Q γ) {v : ℕ → Vertex}
    (hv : Tendsto (fun n : ℕ => grid n (v n)) atTop (𝓝 qx.val)) :
    ∀ᵐ w ∂(γ : Measure Draw), Tendsto (fun n => whole (κ n) (v (κ n)) (w.1 (κ n)))
      atTop (𝓝 (w.2 qx)) := by
  filter_upwards [h.limit,h.entry_small v] with w hw hs
  have ha : Approaches atTop κ (fun n => w.1 (κ n)) w.2 := ⟨h.diverges,hw⟩
  have he := (ha.eval (V := v ∘ κ) (hv.comp h.diverges)).add (hs.comp h.diverges)
  simpa only [Function.comp_def,whole,scaled,add_div,add_zero] using he

end
end KPZ.ReferenceCompact
