module

public import KPZ.RoadLower.Charge

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

open ProbabilityTheory
variable {ω η : Inputs}

def Moderate (Λ : ℕ) (R A : ℝ) (Z : Environment) (X : ℤ → ℤ) (h : ℤ) (m : ℕ) :=
  (∀ i : ℕ, i ≤ m → |(X (h+i):ℝ)-X h| ≤ R) ∧
    ∀ i j : ℕ, i ≤ j → j ≤ m → -A ≤ segment Λ Z X h i j

def Many (m k : ℕ) (h : ℤ) (P : ℤ → Prop) :=
  ∃ S : Finset ℕ, S ⊆ Finset.range k ∧ k ≤ 2*S.card ∧ ∀ i ∈ S, P (time h m i)

theorem many_of_debit (hd : debit Λ θ c b w Z X h m k ≤ b*k/2)
    (hb : 0 < b) :
    Many m k h (fun i => Calm Λ θ c b w Z X i m) := by
  let S := (Finset.range k).filter fun i => Calm Λ θ c b w Z X (time h m i) m
  have hs : debit Λ θ c b w Z X h m k + S.card*b = k*b := by
    unfold S
    rw [debit,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter,← Finset.sum_add_distrib]
    conv_rhs => rw [← nsmul_eq_mul,← Finset.card_range k,← Finset.sum_const]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold penaltyMark
    split <;> simp
  refine ⟨S,Finset.filter_subset _ _,?_,fun i hi => (Finset.mem_filter.mp hi).2⟩
  have he : (k:ℝ) ≤ 2*S.card := by
    apply le_of_mul_le_mul_right _ hb
    linarith only [hs,hd]
  exact_mod_cast he

theorem Many.mono {P Q : ℤ → Prop} (hP : Many m k h P)
    (hp : ∀ i, P i → Q i) : Many m k h Q := by
  obtain ⟨S,hS,hk,hq⟩ := hP
  exact ⟨S,hS,hk,fun i hi => hp _ (hq i hi)⟩

theorem moderate_of_calm {M W A : ℝ} (hp : Calm Λ (4/A) c b w Z X h m)
    (ha : 0 < A) (hw : (w:ℝ) ≤ W) (hw' : 0 < w)
    (hm : b/c+1 ≤ M) (hm' : b ≤ 4*M) (hM : 0 < M) :
    Moderate Λ (M*W) (M*A) Z X h m := by
  refine ⟨fun i hi => (hp.1 i hi).trans
    (mul_le_mul hm hw (by positivity) hM.le),?_⟩
  intro i j hij hj
  have he := (hp.2 i j hij hj).trans hm'
  rw [div_mul_eq_mul_div,← neg_div,div_le_iff₀ ha] at he
  linarith


theorem debit_nonneg (Λ : ℕ) (θ c : ℝ) (hb : 0 ≤ b) (w : ℤ) (Z : Environment)
    (X : ℤ → ℤ) (h : ℤ) (m k : ℕ) :
    0 ≤ debit Λ θ c b w Z X h m k := by
  apply Finset.sum_nonneg
  intro i _
  unfold penaltyMark
  split <;> first | exact le_rfl | assumption

def limit (C c t : ℝ) := 8*(chargeRate C c t + 100)

theorem limit_pos (hC : 1 ≤ C) (c : ℝ) (ht : 0 ≤ t) : 0 < limit C c t := by
  unfold limit chargeRate
  linarith [mass_nonneg (c/3),mass_nonneg 1]

theorem PanelBound.many (H : PanelBound Λ m r w θ c C)
    (hΛ : 0 < Λ) (hv : 0 ≤ Penalty.v Λ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hk : 1 ≤ k) (ht : 0 ≤ t) (hb' : limit C c t*k ≤ θ*((Λ:ℝ)/2))
    (hs : (↑(k*m+r:ℕ):ℝ)*D.card*density Λ ≤ (Λ:ℝ)/4) (h : ℤ)
    (X : Inputs → ℤ → ℤ) (hu : ∀ ω i, |X ω (i+1)-X ω i| ≤ 1)
    (hx : ∀ ω i, h ≤ i → i < h+↑(k*m+r:ℕ) → X ω i ∈ D)
    (hX : ∀ ω, |(X ω h:ℝ)| ≤ t*k*w)
    (hi : Integrable (fun ω => travel Λ ω.1 (X ω) h (k*m+r)) (inputs Λ))
    (hq : θ*(∫ ω, travel Λ ω.1 (X ω) h (k*m+r) ∂inputs Λ) ≤ 100*k) :
    ∃ F : Set Inputs, MeasurableSet F ∧ 3/4 ≤ (inputs Λ).real F ∧
      ∀ᵐ ω ∂inputs Λ, ω ∈ F →
        Many m k h (fun i => Calm Λ θ c (limit C c t) w ω.1 (X ω) i m) := by
  let b := limit C c t
  have hb : 0 < b := limit_pos H.cost _ ht
  obtain ⟨Y,hY,h₁,h₂⟩ := H.charge hΛ hv hθ hθ' hk ht hb.le hb' hs h
  let W := fun ω : Inputs => θ*travel Λ ω.1 (X ω) h (k*m+r) + Y ω
  have hW : Integrable W (inputs Λ) := (hi.const_mul _).add hY
  have hw : 0 ≤ᵐ[inputs Λ] W := by
    filter_upwards [h₂] with ω hω
    exact (debit_nonneg _ _ _ hb.le _ _ _ _ _ _).trans (hω _ (hu ω) (hx ω) (hX ω))
  let W' := hW.aestronglyMeasurable.mk W
  have hwm : Measurable W' := hW.aestronglyMeasurable.measurable_mk
  have hwe : W =ᵐ[inputs Λ] W' := hW.aestronglyMeasurable.ae_eq_mk
  let V := {ω | b*k/2 ≤ W' ω}
  have hm : MeasurableSet V := measurableSet_le measurable_const hwm
  refine ⟨Vᶜ,hm.compl,?_,?_⟩
  · have hh := mul_meas_ge_le_integral_of_nonneg (hw.trans_eq hwe) (hW.congr hwe) (b*k/2)
    rw [← integral_congr_ae hwe] at hh
    unfold W at hh
    rw [integral_add (hi.const_mul θ) hY,integral_const_mul] at hh
    have he : b*k/2*(inputs Λ).real V ≤ b*k/8 := by
      change b*k/2*(inputs Λ).real V ≤ _ at hh
      apply hh.trans
      unfold b limit
      linarith only [h₁,hq]
    rw [probReal_compl_eq_one_sub hm]
    apply le_of_mul_le_mul_left _ (show 0 < b*k by positivity)
    linarith only [he]
  filter_upwards [h₂,hwe] with ω hω he
  intro hf
  have hh : W' ω ≤ b*k/2 := (lt_of_not_ge hf).le
  exact many_of_debit ((hω _ (hu ω) (hx ω) (hX ω)).trans (he.le.trans hh)) hb

end
end KPZ.RoadLower
