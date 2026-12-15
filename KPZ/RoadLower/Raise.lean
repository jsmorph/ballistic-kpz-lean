module

public import KPZ.RoadLower.Events
public import KPZ.Road.Excess

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open Penalty Road Barrier ProbabilityTheory
open scoped Witness Classical

variable {S : Finset Point} {A F G : Set Inputs} {ω η : Inputs} {P : Point}
  {b₀ b₁ : Bool}

structure Raised (S : Finset Point) (ω η : Inputs) : Prop where
  mono : ω.1 ≤ η.1
  off : ∀ p ∉ S, bit p ω = bit p η
  labels : ω.2 = η.2

theorem Raised.empty (h : Raised ∅ ω η) : ω = η := by
  refine Prod.ext ?_ h.labels
  funext i x
  exact h.off (i,x) (by simp)

theorem Raised.insert (h : Raised S ω η) (hb : b₀ ≤ b₁) :
    Raised (insert P S) (setBit P b₀ ω) (setBit P b₁ η) := by
  constructor
  · intro i x
    by_cases he : (i,x)=P
    · subst P
      simpa [setBit] using hb
    simp [setBit,he,h.mono i x]
  · intro p hp
    obtain ⟨h₁,h₂⟩ := not_or.mp (mt Finset.mem_insert.mpr hp)
    rw [bit,bit,setBit_ne h₁,setBit_ne h₁]
    exact h.off p h₂
  exact h.labels

theorem Raised.routes {t : Route} (h : Raised S ω η) (ht : ∀ p ∈ S, t.Avoids p)
    (Λ n : ℕ) (j : ℤ) :
    t.site η = t.site ω ∧ t.charge Λ j n η = t.charge Λ j n ω := by
  induction S using Finset.induction_on generalizing ω with
  | empty => simp [h.empty]
  | @insert p S hp ih =>
    let ξ := setBit p (bit p η) ω
    have hr : Raised S ξ η := by
      constructor
      · intro i x
        by_cases he : (i,x)=p
        · subst p; simp [ξ,setBit,bit]
        simpa [ξ,setBit,he] using h.mono i x
      · intro q hq
        by_cases he : q = p
        · subst q; simp [ξ,bit]
        rw [bit,show ξ=setBit p _ ω from rfl,setBit_ne he]
        exact h.off q (by simp [he,hq])
      exact h.labels
    have hh : t.site ξ = t.site ω ∧ t.charge Λ j n ξ = t.charge Λ j n ω := by
      rcases he : bit p η with _|_
      · have h₁ := h.mono p.1 p.2
        change bit p ω ≤ bit p η at h₁
        have h₂ : bit p ω = false := le_antisymm (h₁.trans he.le) (by simp)
        simp [ξ,he,setBit_same (show ω.1 p.1 p.2 = false from h₂)]
      have h₁ := ht p (by simp)
      unfold ξ
      rw [he]
      exact ⟨funext (fun i => (h₁ ω i).1),h₁.charge _ _ _ _⟩
    obtain ⟨hx,hy⟩ := ih hr (fun q hq => ht q (by simp [hq]))
    exact ⟨hx.trans hh.1,hy.trans hh.2⟩

theorem Rises.setBit (h : Rises (insert P S) F) (b : Bool) :
    Rises S (Road.setBit P b ⁻¹' F) := by
  intro ω η he
  apply h _ _
  intro p hp
  by_cases h' : p=P
  · subst p
    simp [bit]
  rw [bit,bit,setBit_ne h',setBit_ne h']
  exact he p ((Finset.mem_insert.mp hp).resolve_left h')

theorem Rises.toggle (h : Rises S F) (P : Point) :
    Road.setBit P false ⁻¹' F ⊆ Road.setBit P true ⁻¹' F := by
  intro ω
  apply h _ _
  intro p _
  by_cases he : p=P
  · subst p
    simp [bit]
  rw [bit,bit,setBit_ne he,setBit_ne he]

theorem split_bit (Λ : ℕ) (P : Point) (hf : MeasurableSet F) :
    (inputs Λ).real F =
      (inputs Λ).real {ω | bit P ω = false} * (inputs Λ).real (setBit P false ⁻¹' F) +
      (inputs Λ).real {ω | bit P ω = true} * (inputs Λ).real (setBit P true ⁻¹' F) := by
  have he (b : Bool) : (inputs Λ).real ({ω | bit P ω = b} ∩ F) =
      (inputs Λ).real {ω | bit P ω = b} * (inputs Λ).real (setBit P b ⁻¹' F) := by
    have hh : {ω | bit P ω = b} ∩ F = bit P ⁻¹' {b} ∩ setBit P b ⁻¹' F := by
      ext ω
      change (bit P ω = b ∧ ω ∈ F) ↔ (bit P ω = b ∧ setBit P b ω ∈ F)
      exact and_congr_right fun h => by rw [setBit_same h]
    rw [hh,Measure.real,(bit_indep_setBit Λ P b).measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton _) hf,ENNReal.toReal_mul]
    rfl
  rw [← he,← he,← measureReal_union]
  · congr 1
    ext ω
    cases hb : bit P ω <;> simp [hb]
  · exact Set.disjoint_left.mpr fun _ h₁ h₂ => Bool.false_ne_true (h₁.1.symm.trans h₂.1)
  exact ((measurableSet_singleton true).preimage (measurable_bit P)).inter hf

theorem split_univ (Λ : ℕ) (P : Point) :
    (inputs Λ).real {ω | bit P ω = false} + (inputs Λ).real {ω | bit P ω = true} = 1 := by
  simpa using (split_bit Λ P MeasurableSet.univ).symm

theorem mix_bound {a b f g u v p q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) (hf : 0 ≤ f) (hfg : f ≤ g)
    (h₁ : f*u ≤ p) (h₂ : g*u ≤ q) (h₃ : g*v ≤ q) :
    (a*f+b*g)*(a*u+b*v) ≤ a*p+b*q := by
  have hg := hf.trans hfg
  rcases le_total v u with h|h
  · have h₄ : a*u+b*v ≤ u := by linarith only [mul_le_mul_of_nonneg_left h hb,congrArg (fun z => z*u) he]
    apply (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ a*f+b*g)).trans
    linarith only [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb]
  have h₄ := mul_nonneg (mul_nonneg ha hb) (mul_nonneg (sub_nonneg.mpr hfg) (sub_nonneg.mpr h))
  have h₅ : (a*f+b*g)*(a*u+b*v) ≤ a*(f*u)+b*(g*v) := by
    rw [show a=1-b by linarith only [he]] at h₄ ⊢
    linarith only [h₄]
  exact h₅.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₃ hb))

theorem raise_prob (Λ : ℕ) (ha : Rises S A) (hf : MeasurableSet F) (hg : MeasurableSet G)
    (he : ∀ ω ∈ F, ∀ η ∈ A, Raised S ω η → η ∈ G) :
    (inputs Λ).real A * (inputs Λ).real F ≤ (inputs Λ).real (A ∩ G) := by
  induction S using Finset.induction_on generalizing A F G with
  | empty =>
    by_cases hh : A.Nonempty
    · obtain ⟨ω,hω⟩ := hh
      have h : A = Set.univ := Set.eq_univ_of_forall
        (fun η => ha ω η (by simp) hω)
      have hs : F ⊆ A ∩ G := fun η hη =>
        ⟨h.symm ▸ Set.mem_univ _,he η hη η (h.symm ▸ Set.mem_univ _) ⟨le_rfl,fun _ _ => rfl,rfl⟩⟩
      exact (show _ ≤ (inputs Λ).real F by simp [h]).trans (measureReal_mono hs)
    simp [Set.not_nonempty_iff_eq_empty.mp hh]
  | @insert P S _ ih =>
    have aux (b c : Bool) (hbc : b ≤ c) :
        (inputs Λ).real (setBit P c ⁻¹' A) * (inputs Λ).real (setBit P b ⁻¹' F) ≤
          (inputs Λ).real (setBit P c ⁻¹' (A ∩ G)) :=
      ih (ha.setBit c) (hf.preimage (measurable_setBit _ _)) (hg.preimage (measurable_setBit _ _))
        (fun ω hω η hη h => he _ hω _ hη (h.insert hbc))
    rw [split_bit Λ P ha.measurable,split_bit Λ P hf,split_bit Λ P (ha.measurable.inter hg)]
    exact mix_bound measureReal_nonneg measureReal_nonneg (split_univ Λ P) measureReal_nonneg
      (measureReal_mono (ha.toggle P)) (aux false false le_rfl) (aux false true (by decide))
      (aux true true le_rfl)

end
end KPZ.RoadLower
