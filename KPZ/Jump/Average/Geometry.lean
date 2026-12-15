module

public import KPZ.Jump.Average.Probe

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

namespace Average

open Fixed

variable {P Q₀ : FieldLaw} {ρ : ProbabilityMeasure ℝ} {μ μ' : Measure Duo}
    {S T₀ : Set ℝ} {θ : Params}

structure Cut (M d x : ℝ) (S : Set ℝ) : Prop where
  size : 1 ≤ M
  compact : IsCompact S
  nonempty : S.Nonempty
  sub : S ⊆ Icc (-M) M
  center : x ∈ Icc (-M) M
  near : ∀ y ∈ Icc (-M) M, y ∉ S →
    |y-x| ≤ 20*d ∧ ∃ v ∈ S, |y-v| ≤ 20*d

theorem cut_outside (hM : 1 ≤ M) (hd : 0 < d) (hs : 20*d ≤ 1) (hi : i ≤ count M d) :
    Cut M d (center M d i) (outside M d (location M d i)) := by
  let z := location M d i
  have hz : |center M d i-z| ≤ d := center_close hM hd hi
  have h₀ : -M ≤ M := by linarith
  refine ⟨hM,?_,?_,fun _ hy => hy.1,center_mem hM _ _,?_⟩
  · have hc : IsClosed {v : ℝ | v ≤ z-3*d ∨ z+5*d ≤ v} :=
      (isClosed_le continuous_id continuous_const).union
        (isClosed_le continuous_const continuous_id)
    exact isCompact_Icc.inter_right hc
  · by_cases hl : -M ≤ z-3*d
    · exact ⟨-M,⟨le_rfl,h₀⟩,Or.inl hl⟩
    exact ⟨M,⟨h₀,le_rfl⟩,Or.inr (by change z+5*d ≤ M;linarith)⟩
  intro y hy hn
  have hl : z-3*d < y := lt_of_not_ge fun h => hn ⟨hy,Or.inl h⟩
  have hr : y < z+5*d := lt_of_not_ge fun h => hn ⟨hy,Or.inr h⟩
  constructor
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hz
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  by_cases h : -M ≤ z-3*d
  · refine ⟨z-3*d,⟨⟨h,hl.le.trans hy.2⟩,Or.inl le_rfl⟩,?_⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨z+5*d,⟨⟨hy.1.trans hr.le,by linarith⟩,Or.inr le_rfl⟩,?_⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem value_max (τ : Time) (hs : IsCompact S) (hn : S.Nonempty) (w : Pair) (y : ℝ) :
    IsGreatest (offer τ w y '' S) (value τ S w y) := by
  have hc : Continuous (offer τ w y) :=
    continuous_offer continuous_const continuous_const continuous_const continuous_id
  obtain ⟨v,hv,he⟩ := hs.exists_isMaxOn hn hc.continuousOn
  have hi : IsGreatest (offer τ w y '' S) (offer τ w y v) := by
    refine ⟨⟨v,hv,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact he hz
  rw [value,hi.csSup_eq]
  exact hi

theorem offer_osc (hf : Osc (M+2) d δ f)
    (hF : Modulus.Endpoints 0 τ.val τ.property M (20*d) δ F)
    (hy : |y| ≤ M) (hx : x ∈ Icc (-M) M) (hz : z ∈ Icc (-M) M) (hd : |x-z| ≤ 20*d) :
    offer τ (f,F) y x ≤ offer τ (f,F) y z + 2*δ := by
  have hx' := abs_le.mpr hx
  have hz' := abs_le.mpr hz
  have h₁ := (abs_le.mp (hf x z (by linarith only [hx']) (by linarith only [hz']) hd)).2
  have h₂ := (abs_le.mp (hF x z y hx' hz' hy hd).1).2
  simp only [offer]
  linarith only [h₁,h₂]

end Average

end
end KPZ.Jump
