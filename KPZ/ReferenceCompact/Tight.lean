module

public import KPZ.ReferenceCompact.Corners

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

theorem moments (hp : 1 ≤ p) (hL : IsCompact L) (hne : L.Nonempty) :
    ∃ B : ℝ≥0, ∀ᶠ n in atTop,
      (∀ o : L, (∫⁻ f, ENNReal.ofReal (|f o|^p) ∂(law n : Measure Passage)) ≤ B) ∧
      ∀ x y : L, (∫⁻ f, ENNReal.ofReal (dist (f x) (f y)^p) ∂(law n : Measure Passage)) ≤
          ENNReal.ofReal (B*dist (x:R4up) (y:R4up)^(1/3*p)) := by
  obtain ⟨K,hK,h⟩ := corners hL hne
  obtain ⟨C,hC,hg⟩ := within_grid hK hp
  let B : ℝ≥0 := ⟨(81*C)^p,by positivity⟩
  have hp' := zero_lt_one.trans_le hp
  refine ⟨B,?_⟩
  filter_upwards [h] with n hn
  have hm (o : L) : Measurable (fun z => sample n z o) :=
    (ContinuousMap.measurable_eval _).comp (measurable_sample _)
  have hc (x : L) (i : Vertex) (hi : atCorner n x.val i) :=
    hn.2 x.val x.property i hi
  have hu := hn.1
  constructor
  · intro o
    rw [law_eq,lintegral_map (by
      have ht : Measurable (fun f : Passage => |f o|) :=
        continuous_abs.measurable.comp (ContinuousMap.measurable_eval _)
      exact (ht.pow_const p).ennreal_ofReal) (measurable_sample n),ENNReal.coe_nnreal_eq]
    apply le_trans _ (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hC.le
      (show C ≤ 81*C by linarith) hp'.le))
    apply Intrinsic.moment_of_norm (hm o) hp' hC.le
    exact rectangle_le (ENNReal.one_le_ofReal.mpr hp)
      (fun i hi => (hg n).single i (hc o i hi))
  intro x y
  change _ ≤ ENNReal.ofReal ((81*C)^p*_)
  rw [law_eq,lintegral_map (by fun_prop) (measurable_sample _),
    Real.rpow_mul dist_nonneg,← Real.mul_rpow (by positivity) (by positivity)]
  simp only [Real.dist_eq]
  apply Intrinsic.moment_of_norm ((hm x).sub (hm y)) hp' (by positivity)
  exact Interpolation.increment (z := x.val.val) (z' := y.val.val)
    (X := (n:ℝ)^2) (T := (n:ℝ)^3/2)
    (ENNReal.one_le_ofReal.mpr hp) (by positivity) (by positivity) hC.le
    (by norm_num : (0:ℝ) < 1/3) (by norm_num)
    (fun i j hi hj => (hg n).diff i j (hc x i hi) (hc y j hj))

theorem tight : IsTightMeasureSet (range fun n => (law n : Measure Passage)) := by
  apply isTightMeasureSet_of_local_increment_moments (d := 4) (by decide) _
    Intrinsic.coordinates law 15 (1/3*15) (by norm_num) (by norm_num)
  intro L hL hne
  obtain ⟨B,hb⟩ := moments (by norm_num : (1:ℝ) ≤ 15) hL hne
  obtain ⟨o,ho⟩ := hne
  exact ⟨⟨o,ho⟩,B,hb.mono (fun _ h => ⟨h.1 _,h.2⟩)⟩

def Converges (κ : ℕ → ℕ) (Q : FieldLaw) : Prop :=
  Tendsto κ atTop atTop ∧ Tendsto (fun j => law (κ j)) atTop (𝓝 Q)

theorem subsequence :
    ∃ (Q : FieldLaw) (κ : ℕ → ℕ), StrictMono κ ∧ Converges κ Q := by
  obtain ⟨Q,κ,hκ,h⟩ := exists_subseq_tendsto_of_tight law tight
  exact ⟨Q,κ,hκ,hκ.tendsto_atTop,h⟩

end
end KPZ.ReferenceCompact
