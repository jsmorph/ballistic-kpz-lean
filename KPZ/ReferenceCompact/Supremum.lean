module

public import KPZ.ReferenceCompact.Tight
public import KPZ.Intrinsic.LimitMoment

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

open Intrinsic (supPower)

theorem holder (hp : 15 ≤ p) (hL : IsCompact L) (hne : L.Nonempty)
    {b : ℝ≥0} (hb : (b:ℝ) ∈ Ioo 0 ((1/3*p-4)/p)) :
    ∃ M : ℝ≥0, ∀ᶠ n in atTop,
      (∫⁻ f, holderSeminormPow p.toNNReal b (f.restrict L) ∂(law n : Measure Passage)) ≤ M := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  obtain ⟨D,hD,hc⟩ := Intrinsic.compact_cover hL
  have hp' : 0 < p := by linarith
  have he := Real.coe_toNNReal p hp'.le
  obtain ⟨R,hr⟩ := exists_holderSeminormPow_moment_le D 4 p.toNNReal (1/3*p) b
    hD (by norm_num) (Real.toNNReal_pos.mpr hp') (by linarith) (by rwa [he])
  obtain ⟨B,hB⟩ := moments (by linarith only [hp] : 1 ≤ p) hL hne
  refine ⟨B*R (Metric.diam (univ : Set L)),?_⟩
  filter_upwards [hB] with n hn
  let g (f : Passage) := f.restrict L
  have hg : Measurable g := (ContinuousMap.continuous_restrict L).measurable
  have hinc (x y : L) :
      (∫⁻ f, ENNReal.ofReal (dist (f x) (f y)^(p.toNNReal:ℝ))
        ∂((law n).map g : Measure C(L,ℝ))) ≤ ENNReal.ofReal ((B:ℝ)*dist x y^(1/3*p)) := by
    rw [he,ProbabilityMeasure.toMeasure_map,lintegral_map (by fun_prop) hg]
    exact hn.2 x y
  have ht := hr L hc B ((law n).map g) hinc
  rw [ProbabilityMeasure.toMeasure_map,lintegral_map (measurable_holderSeminormPow _ _) hg,
    ← ENNReal.coe_mul] at ht
  exact ht

theorem limit_large (h : Converges κ Q) (hp : 15 ≤ p) (hL : IsCompact L)
    (hne : L.Nonempty) : (∫⁻ f, supPower L p f ∂(Q : Measure Passage)) ≠ ∞ := by
  have hp' : 0 < p := by linarith
  obtain ⟨t,ht,ht'⟩ := exists_between (show 0 < (1/3*p-4)/p by
    exact div_pos (by linarith) hp')
  let b : ℝ≥0 := ⟨t,ht.le⟩
  obtain ⟨M,hM⟩ := holder hp hL hne (b := b) ⟨ht,ht'⟩
  obtain ⟨B,hB⟩ := moments (by linarith only [hp] : 1 ≤ p) hL hne
  let o : L := ⟨hne.choose,hne.choose_spec⟩
  let d := ENNReal.ofReal ((Metric.diam L)^((b:ℝ)*p))
  have hm : Measurable (fun f : Passage => ENNReal.ofReal (|f o|^p)) :=
    ((continuous_abs.measurable.comp (ContinuousMap.measurable_eval _)).pow_const p).ennreal_ofReal
  apply ne_top_of_le_ne_top (show ENNReal.ofReal (2^p) * (B+d*M) ≠ ∞ by unfold d;finiteness)
  apply Intrinsic.supPower_limit hL hp' h.2
  filter_upwards [h.1.eventually hB,h.1.eventually hM] with n hn hl
  apply (lintegral_mono (Intrinsic.supPower_holder hL o hp' (show 0 < b from ht))).trans
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (add_le_add (hn.1 o) (mul_le_mul_right hl _)) _

theorem Converges.moments (h : Converges κ Q) (L : Set R4up) (hL : IsCompact L)
    (p : ℝ) (hp : 0 < p) : (∫⁻ f, supPower L p f ∂(Q : Measure Passage)) ≠ ∞ := by
  rcases L.eq_empty_or_nonempty with he|hne
  · simp [he,supPower]
  have hl := limit_large h (le_max_left 15 p) hL hne
  exact ne_top_of_le_ne_top (by finiteness)
    (Intrinsic.supPower_moment_le hp (le_max_right 15 p) Q le_rfl)

end
end KPZ.ReferenceCompact
