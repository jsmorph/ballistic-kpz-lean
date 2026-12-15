module

public import KPZ.RoadLower.DualSum

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open Penalty Road Barrier ProbabilityTheory Activation
open scoped Witness Classical

variable {Λ k m n r R : ℕ} {h l : ℤ} {D : Box} {S : Finset Point}
  {ω η : Inputs} {f g : Route} {v : Option D} {u : Fin k → Option D}
  {ρ W E a b C p : ℝ} {Z Z' : Environment} {X : ℤ → ℤ}

variable {Ω : Box} {F G : Set Inputs}

structure Arches (Λ m k r R : ℕ) (D Ω : Box) (ρ W E p a C : ℝ) : Prop where
  positive : 0 < Λ
  centers : 0 < D.card
  chance : ArchChance Λ m R W E p
  widen : ∀ z ∈ D, KPZ.window z R ⊆ Ω
  rate : 0 < ρ
  bound : ρ ≤ 1
  width : 0 < W
  near : (2:ℝ)*r ≤ W
  saving : 0 < E
  number : 0 < a
  prob : 0 < p
  enough : 8*a*D.card ≤ ρ^2*k*(2*r+1)
  overlap : (k:ℝ)*ρ^2*(4*R+1) ≤ C*D.card

def ManyGood (Λ m k : ℕ) (f : Route) (h : ℤ) (W E : ℝ) :=
  ∃ F : Set Inputs, MeasurableSet F ∧ 3/4 ≤ (inputs Λ).real F ∧
    ∀ᵐ ω ∂inputs Λ, ω ∈ F →
      Many m k h (fun j => Moderate Λ (W/4) (E/2) ω.1 (f.site ω) j m)

theorem old_set (hΛ : 0 < Λ) (hg : ManyGood Λ m k f h W E)
    (ha : 0 < a) (hb : f.budget Λ l n ≤ a/4) (g : Route) :
    ∃ F : Set Inputs, MeasurableSet F ∧ 1/2 ≤ (inputs Λ).real F ∧
      (∀ ω ∈ F, f.defect Λ l n ω ≤ a ∧ 0 ≤ g.defect Λ l n ω) ∧
      ∀ᵐ ω ∂inputs Λ, ω ∈ F →
        Many m k h (fun j => Moderate Λ (W/4) (E/2) ω.1 (f.site ω) j m) := by
  obtain ⟨F,hF,hf,h⟩ := hg
  let s := {ω | a ≤ f.defect Λ l n ω}
  let t := {ω | 0 ≤ g.defect Λ l n ω}
  have hs : (inputs Λ).real s ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hb,defect_bad hΛ f l n a]
  have ht : (inputs Λ).real tᶜ = 0 := by
    have he : inputs Λ tᶜ = 0 := g.defect_nonneg hΛ l n
    simp [Measure.real,he]
  have hm : MeasurableSet s := measurableSet_le measurable_const (f.defect_regular Λ l n).1
  have hm' : MeasurableSet t := measurableSet_le measurable_const (g.defect_regular Λ l n).1
  refine ⟨F ∩ (sᶜ ∩ t),hF.inter (hm.compl.inter hm'),?_,
    fun ω hω => ⟨(lt_of_not_ge hω.2.1).le,hω.2.2⟩,?_⟩
  · have he : F ⊆ F ∩ (sᶜ ∩ t) ∪ (s ∪ tᶜ) := by
      intro ω hω
      by_cases hs : ω ∈ s
      · exact Or.inr (Or.inl hs)
      by_cases ht : ω ∈ t
      · exact Or.inl ⟨hω,hs,ht⟩
      exact Or.inr (Or.inr ht)
    have hx := (measureReal_mono he (measure_ne_top (inputs Λ) _)).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
    linarith only [hx,hs,ht,hf]
  filter_upwards [h] with ω hω hw
  exact hω hw.1

def fraction (a C p : ℝ) :=
  a/4*min (1/4) (((1-exp (-a))*(1/2))^2 / exp (C/p))

theorem fraction_pos (ha : 0 < a) (C p : ℝ) : 0 < fraction a C p := by
  have h : 0 < 1-exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold fraction
  positivity

theorem strips_separate (h : ℤ) (k m : ℕ) (Ω : Box) :
    Pairwise (fun i j : Fin k => Disjoint (strip Ω (time h m i.val) m)
      (strip Ω (time h m j.val) m)) := by
  have he (i j : Fin k) (hi : i < j) : time h m i.val + m ≤ time h m j.val := by
    rw [← time_succ,time,time]
    exact add_le_add_right (Int.ofNat_le.mpr (Nat.mul_le_mul_right m hi)) _
  intro i j hij
  rcases lt_or_gt_of_ne hij with h₁|h₁
  · exact strip_disjoint (he i j h₁)
  exact (strip_disjoint (he j i h₁)).symm

theorem strip_panels (h : ℤ) (k m : ℕ) (Ω : Box) (i : Fin k) :
    strip Ω (time h m i.val) m ⊆ strip Ω h (k*m) := by
  apply strip_subset (Finset.Subset.refl _)
  · unfold time; omega
  rw [← time_succ,time]
  exact add_le_add_right (Int.ofNat_le.mpr (Nat.mul_le_mul_right m i.isLt)) _

theorem Arches.chance_bound (H : Arches Λ m k r R D Ω ρ W E p a C)
    (hgood : ManyGood Λ m k f h W E)
    (hcent : ∀ ω i, i < k → KPZ.window (f.site ω (time h m i)) r ⊆ D)
    (havoid : ∀ p ∈ strip Ω h (k*m), g.Avoids p)
    (hleft : ∀ ω, f.site ω l = g.site ω l) (hright : ∀ ω, f.site ω (l+n) = g.site ω (l+n))
    (hl : l ≤ h) (hl' : h+↑(k*m:ℕ) ≤ l+n)
    (hb : f.budget Λ l n ≤ ((a/ρ)*(E/4))/4) :
    ((1-exp (-a))*(1/2))^2 / exp (C/p) ≤
      (inputs Λ).real {ω | (a/ρ)*(E/4) ≤ g.defect Λ l n ω} := by
  let b := (a/ρ)*(E/4)
  have hρ := H.rate
  have hE := H.saving
  have ha := H.number
  have hδ : 0 < 1-exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  obtain ⟨F,hF,hf,hθ,hm⟩ := old_set H.positive hgood (by positivity) hb g
  let U (v : Fin k → Option D) := F ∩ {ω | a ≤ ρ*count Λ m r W E h f v ω}
  have hu (v) : MeasurableSet (U v) :=
    hF.inter (measurableSet_le measurable_const ((count_measurable _ _ _ _ _ _ _ _).const_mul _))
  have h₁ : (1-exp (-a))*(1/2) ≤
      ∑ v, (∏ i, flag D ρ (v i))*(inputs Λ).real (U v) := by
    refine (mul_le_mul_of_nonneg_left hf hδ.le).trans
      (score_total Λ (flag_nonneg D hρ.le H.bound) hu hF ?_)
    filter_upwards [hm] with ω hω hw
    have hc := count_chance H.centers hρ.le H.bound H.enough (hω hw) (hcent ω)
    simpa only [U,ind_eq,Set.mem_inter_iff,Set.mem_ofPred_eq,hw,true_and] using hc
  obtain ⟨V,hV,hv,hz⟩ := dual_good H.positive
  let G := {ω | b ≤ g.defect Λ l n ω}
  have hg : MeasurableSet G := measurableSet_le measurable_const (g.defect_regular Λ l n).1
  let M := fun i : Fin k => marked Λ m R D (time h m i.val) W E
  have h₂ (v : Fin k → Option D) (ω) (hω : ω ∈ U v) (η) (hη : η ∈ jointly M v)
      (hr : Raised (strip Ω h (k*m)) ω η) : η ∈ G ∪ V := by
    by_cases ht : η ∈ V
    · exact Or.inr ht
    exact Or.inl (defect_transfer (hz η ht) H.near H.width hr havoid
      (hleft ω) (hright ω) hl hl' hη hρ hE hω.2 (hθ ω hω.1).1 (hθ ω hω.1).2)
  have h₃ := mixture Λ (flag_nonneg D hρ.le H.bound)
    (fun i : Fin k => marked_rises Λ m R D (time h m i.val) W E H.widen)
    (fun i => marked_prob H.chance H.prob D (time h m i.val))
    (strip_panels h k m Ω) (strips_separate h k m Ω) hu (hg.union hV) h₂ (by positivity) h₁
    (exp_pos (C/p)) (second_bound H.chance H.prob H.centers hρ.le H.bound H.overlap _)
  apply (div_le_iff₀' (exp_pos _)).mpr
  refine h₃.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  exact (measureReal_union_le G V).trans (by rw [hv,add_zero])

theorem Arches.budget (H : Arches Λ m k r R D Ω ρ W E p a C)
    (hgood : ManyGood Λ m k f h W E)
    (hcent : ∀ ω i, i < k → KPZ.window (f.site ω (time h m i)) r ⊆ D)
    (havoid : ∀ p ∈ strip Ω h (k*m), g.Avoids p)
    (hleft : ∀ ω, f.site ω l = g.site ω l) (hright : ∀ ω, f.site ω (l+n) = g.site ω (l+n))
    (hl : l ≤ h) (hl' : h+↑(k*m:ℕ) ≤ l+n) :
    fraction a C p * E / ρ ≤ f.budget Λ l n + g.budget Λ l n := by
  let b := (a/ρ)*(E/4)
  have hρ := H.rate
  have hE := H.saving
  have ha := H.number
  have hb : 0 < b := by unfold b; positivity
  rw [fraction,show a/4 * min (1/4) (((1-exp (-a))*(1/2))^2 / exp (C/p)) * E / ρ =
    b*min (1/4) (((1-exp (-a))*(1/2))^2 / exp (C/p)) by unfold b; ring]
  rcases le_total (f.budget Λ l n) (b/4) with hu|hu
  · refine (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (H.chance_bound hgood hcent havoid hleft hright hl hl' hu))
      hb.le).trans ?_
    exact (defect_bad H.positive g l n b).trans
      (le_add_of_nonneg_left (f.budget_nonneg H.positive _ _))
  refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le).trans ?_
  linarith only [hu,g.budget_nonneg H.positive l n]

end
end KPZ.RoadLower
