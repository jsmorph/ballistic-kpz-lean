module

public import KPZ.ReferenceSpatial.Bands

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Spatial Comparison.Endpoint
variable {Q : FieldLaw} {τ : Time} {γ : ProbabilityMeasure Realization} {κ : ℕ → ℕ} {ι : Type} [Fintype ι]
variable {lft rgt : ι → ℝ} {L ε δ : ℝ}

def Diagonal : Prop :=
  ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ τ : Time, ∀ u : ℝ, 1 ≤ u →
    ∀ᶠ n in atTop, ∀ i : ℤ, Except field (C*exp (-u))
      (Confined i (half τ.val n) (C*u^p*canonicalWidth τ*n^2))

theorem finite (hc : Coupled Q τ γ κ) (hL : 0 < L) (hδ : 0 ≤ δ)
    (hB : 0 ≤ B) (hR : L+B+canonicalWidth τ ≤ R*canonicalWidth τ)
    (hd : Separated τ R lft rgt)
    (hw : ∀ᶠ n in atTop, ∀ i : ℤ, Except field δ
      (Confined i (half τ.val n) (B*(n:ℝ)^2))) :
    ∃ P : ProbabilityMeasure (Family ι),
      MeasurePreserving Prod.fst (P : Measure (Family ι)) Q ∧
      MeasurePreserving Prod.snd (P : Measure (Family ι))
        (Measure.pi fun _ => (Q : Measure Passage)) ∧
      Except (P : Measure (Family ι)) (Fintype.card ι*((δ+δ)+(δ+δ)))
        (Agree lft rgt L τ) := by
  apply transfer hc hL (by positivity)
  have ht : Tendsto (fun n : ℕ => canonicalWidth τ*(n:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (canonicalWidth_pos τ)
  have h₀ := eventually_all.mpr (fun i => sites_fit τ (lft i) (rgt i) L)
  filter_upwards [ht.eventually_ge_atTop 1,eventually_gt_atTop 0,hw,h₀] with n h₁ hn h₂ h₃
  obtain ⟨P,hf,hg,he⟩ := match_strips (hc.lattice n) (tubes_disjoint hn h₁ hB hR hd)
  have hp : Joint γ P := ⟨hf,hg⟩
  have hs (i) : Except (γ : Measure Realization) (δ+δ)
      (fun v => Guards τ n (lft i) (rgt i) L B (v.1 n)) :=
    ((h₂ _).and (h₂ _)).pull (hc.lattice n)
  have hu (i) := ((hs i).pull hf).and ((hs i).pull (hp.eval i))
  refine ⟨P,hp,?_⟩
  apply (simultaneous hu).eventually
  filter_upwards [he] with w hh h i x hx y hy
  exact kernel_match (h₃ i) (h i).1 (h i).2 (hh i) hx hy

theorem reduction (ha : Approximation Q) (h : Diagonal) : Spatial.KernelBound Q := by
  obtain ⟨C,p,hC,hp,hw⟩ := h
  intro A q hA hq
  have hc := zero_lt_one.trans_le hC
  have ha' := zero_lt_one.trans_le hA
  refine ⟨4*C+A+1,max p q,by linarith,hp.trans (le_max_left _ _),?_⟩
  intro τ u M R hu hM hr ι _ a b _ _ hd
  obtain ⟨γ,κ,hγ⟩ := ha τ
  have hu' := zero_lt_one.trans_le hu
  have ht := canonicalWidth_pos τ
  have h₁ := Real.rpow_le_rpow_of_exponent_le hu (le_max_left p q)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hu (le_max_right p q)
  have h₃ := Real.one_le_rpow hu (zero_le_one.trans (hp.trans (le_max_left p q)))
  have h₄ : A*u^q+C*u^p+1 ≤ R := by
    linarith only [hr,mul_le_mul_of_nonneg_left h₁ hc.le,
      mul_le_mul_of_nonneg_left h₂ ha'.le,h₃,show 0 ≤ C*u^(max p q) by positivity]
  have hR : A*u^q*canonicalWidth τ + C*u^p*canonicalWidth τ + canonicalWidth τ ≤
      R*canonicalWidth τ := by
    linarith only [mul_le_mul_of_nonneg_right h₄ ht.le]
  obtain ⟨P,hf,hg,he⟩ := finite hγ (by positivity) (by positivity) (by positivity)
    hR hd (hw τ u hu)
  refine ⟨P,hf,hg,he.mono ?_⟩
  have hm : 1 ≤ M+1 := by linarith
  calc
    _ = 4*C * Fintype.card ι * 1 * exp (-u) := by ring
    _ ≤ _ := by gcongr;linarith

end
end KPZ.ReferenceSpatial
