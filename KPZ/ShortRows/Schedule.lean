module

public import KPZ.ShortRows.Bundle

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates

namespace Bundle

variable {R U W : Set Tile} {S : Set ℝ} {C ε : ℝ} (B : Bundle R U W S C ε)

def original : Set Pair :=
  {y | ∀ b c i, assignment W b c y ∈ (B.sys i).original}

def test (j : B.Entry) := (B.sys j.1).test j.2

theorem test_measurable (j : B.Entry) : MeasurableSet (B.test j) :=
  (B.sys j.1).measured _

theorem original_measurable : MeasurableSet B.original := by
  simp only [original,Set.ofPred_forall]
  exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun c =>
    MeasurableSet.iInter fun i =>
      (B.sys i).measurable.preimage (assignment_law W b c).measurable

theorem original_depends : Local R (fun y => y ∈ B.original) := by
  intro y z h₁ h₂
  apply propext
  exact forall_congr' fun b => forall_congr' fun c => forall_congr' fun i =>
    (B.sys i).depends ((assignment_same (y := y) (z := z) ⟨h₁,h₂⟩ W b c).mono (B.rows i))

theorem original_bound : freshLaw.real B.originalᶜ ≤ 16*ε := by
  have ht (b c : Bool) (i : Row) :
      freshLaw.real (assignment W b c ⁻¹' (B.sys i).original)ᶜ ≤ ε := by
    rw [← Set.preimage_compl,(assignment_law W b c).measureReal_preimage
      (B.sys i).measurable.compl.nullMeasurableSet]
    exact (B.sys i).bound
  have h := all_good (μ := freshLaw)
    (G := fun b => {y | ∀ c i, assignment W b c y ∈ (B.sys i).original}) fun b =>
      all_good (G := fun c => {y | ∀ i, assignment W b c y ∈ (B.sys i).original}) fun c =>
        all_good (G := fun i => assignment W b c ⁻¹' (B.sys i).original) (ht b c)
  refine h.trans_eq ?_
  simp only [Fintype.card_bool,Row.card]
  push_cast
  ring

def Sound (S : Set ℝ) (W : Set Tile) (p : Pair) :=
  ∀ b c, Coarse.Sound S (assignment W b c p)

theorem sound_ae (hS : ∀ᵐ y ∂law, Coarse.Sound S y) : ∀ᵐ p ∂freshLaw, Sound S W p :=
  ae_all_iff.mpr fun b => ae_all_iff.mpr fun c =>
    (assignment_law W b c).quasiMeasurePreserving.ae hS

variable {B} (a : B.Draws)

def good : Set Pair := B.original ∩ {p | ∀ b, pick b p ∈ a.pass B.test}

theorem good_measurable : MeasurableSet (good a) := by
  apply B.original_measurable.inter
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun b =>
    (a.pass_measurable B.test_measurable).preimage (pick_law (μ := law) b).measurable

theorem good_local : Local R (fun p => p ∈ good a) := by
  intro y z h₁ h₂
  have he : Depends R (a.pass B.test) := a.pass_depends
    (fun j => (B.contained j).trans B.small) (fun j => fun _ _ h =>
      (B.sys j.1).localTest _ (h.mono (B.rows _)))
  apply propext
  exact and_congr (iff_of_eq (B.original_depends (u := y) (v := z) h₁ h₂))
    (forall_congr' fun b => he (pick_same (y := y) (z := z) ⟨h₁,h₂⟩ b))

theorem good_bound {n : ℕ} (hn : Fintype.card B.Entry ≤ 4*n) (hε : 0 ≤ ε) :
    freshLaw.real (good a)ᶜ ≤ 16*((1+n)*ε) := by
  have h := a.pass_bound B.test_measurable (ε := ε) fun j => (B.sys j.1).fail _
  have hh : ∀ b, freshLaw.real (pick b ⁻¹' a.pass B.test)ᶜ ≤ 2*(Fintype.card B.Entry*ε) := by
    intro b
    rw [← Set.preimage_compl,(pick_law (μ := law) b).measureReal_preimage
      (a.pass_measurable B.test_measurable).compl.nullMeasurableSet]
    exact h
  have ht := all_good (μ := freshLaw) (G := fun b => pick b ⁻¹' a.pass B.test) hh
  rw [Fintype.card_bool] at ht
  rw [good,Set.compl_inter]
  refine (measureReal_union_le _ _).trans ((add_le_add B.original_bound ht).trans ?_)
  have hk := (Nat.cast_le (α := ℝ)).mpr hn
  push_cast at hk ⊢
  linarith only [mul_le_mul_of_nonneg_right hk hε]

def Valid (y : Pair) (t : a.X × a.X) :=
  (∀ b, a.ok (pick b y,pick b t)) ∧
  ∀ I, Sound S W (a.joint I (y,t))

theorem valid_ae (hS : ∀ᵐ y ∂law, Coarse.Sound S y) :
    ∀ᵐ p ∂freshLaw, ∀ᵐ t ∂a.μ.prod a.μ, Valid a p t := by
  have h : ∀ᵐ p ∂freshLaw.prod (a.μ.prod a.μ), ∀ I, Sound S W (a.joint I p) :=
    ae_all_iff.mpr fun I => (a.joint_quasi I).ae (sound_ae hS)
  filter_upwards [a.both_ok (fun j => ((B.sys j.1).op j.2).measurable),
    Measure.ae_ae_of_ae_prod h] with _ h₁ h₂ using h₁.and h₂

variable {y : Pair} {t : a.X × a.X}

theorem Valid.available (hv : Valid a y t) (b : Bool) (i : Row)
    (I : Finset (B.cat i).Entry) (hI : (B.cat i).Compatible I) :
    ∃ z, (B.cat i).Writes (outputs a i (pick b y) (pick b t)) I (pick b y) z ∧
      Coarse.Sound S z := by
  let J : B.Plans := fun _ => Function.update (fun j => (∅ : Finset (B.cat j).Entry)) i I
  have hJ (c : Bool) (j : Row) : (B.cat j).Compatible (J c j) := by
    by_cases h : j = i
    · subst j; simpa [J] using hI
    · simp [J,Function.update_of_ne h,Layout.Catalogue.Compatible]
  have ht := paired a J hJ y t b i
  rw [show J b i = I by simp [J]] at ht
  exact ⟨_,ht,by simpa only [assignment_self] using hv.2 (B.pair J) b b⟩

theorem Valid.prepared (hv : Valid a y t) (hy : y ∈ B.original) (hs : Sound S W y)
    (ht : ∀ b, (pick b y,pick b t) ∈ a.trial B.test) (b : Bool) (i : Row) :
    (B.cat i).Prepared S (pick b y) (outputs a i (pick b y) (pick b t)) := by
  apply (B.sys i).prepared (v := fun j => a.draw ⟨i,j⟩ (pick b t))
  · simpa only [assignment_self] using hs b b
  · simpa only [assignment_self] using hy b b i
  · exact fun j => (hv.1 b ⟨i,j⟩).1
  · exact fun j => (hv.1 b ⟨i,j⟩).2.1
  · exact fun j => (hv.1 b ⟨i,j⟩).2.2
  · exact fun j => ht b ⟨i,j⟩

abbrev Targets (B : Bundle R U W S C ε) (ι : Row → Type) :=
  Bool → ∀ i, Data (ι i) (B.layout i).r (B.layout i).D (B.layout i).δ

def Achieves {ι : Row → Type} (d : B.Targets ι) (p q : Pair) :=
  ∀ b c i, Outcome (d (Row.label i b c) i) S (B.layout i).u
    ((B.layout i).cut (B.layout i).K) (B.layout i).saving (B.layout i).H (B.layout i).e
    (assignment W b c p) (assignment W b c q)

theorem Valid.plan (hv : Valid a y t) (hy : y ∈ B.original) (hs : Sound S W y)
    (ht : ∀ b, (pick b y,pick b t) ∈ a.trial B.test) {ι : Row → Type} (d : B.Targets ι) :
    ∃ I, Achieves d y (a.joint I (y,t)) := by
  have hg (b : Bool) (i : Row) :=
    (hv.prepared a hy hs ht b i).plan (d b i) (hv.available a b i)
  choose I hI hh using hg
  refine ⟨B.pair I,fun b c i => ?_⟩
  exact hh (Row.label i b c) i _ _ (B.share i _ b c) (hs b c) (hv.2 _ b c)
    ((B.sys i).valid _ (hy b c i) (hs b c)).1 (assigned a I hI y t b c i)

theorem succeeds {n : ℕ} (hn : Fintype.card B.Entry ≤ n)
    (hd : (C^Fintype.card B.Entry)^2 ≤ (C^n)^2) (hS : ∀ᵐ y ∂law, Coarse.Sound S y) :
    ∀ᵐ y ∂freshLaw, y ∈ good a → ∀ (ι : Row → Type) (d : B.Targets ι),
      let m := a.modify B.contained B.small hd
      Sampler.chance n ≤ m.ν.real {z | Achieves d y (m.act (y,z))} := by
  filter_upwards [sound_ae (W := W) hS,valid_ae a hS] with y hs hv hy ι d
  apply a.probability B.contained B.small hd hn B.test_measurable hy.2
    (E := {q | Achieves d y q})
  filter_upwards [hv] with t ht using fun h => ht.plan a hy.1 hs h d

end Bundle

end
end KPZ.ShortRows
