module

public import KPZ.Tests.Buffer

@[expose] public section

namespace KPZ.Tests

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction ProbabilityTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {c : Setup} {P T R t : ℕ}

def before (c : Setup) (P t : ℕ) : Set Point :=
  {p | p.1 < (t:ℤ)*c.f.layers-(nodeRadius P:ℤ)*c.f.layers}

def after (c : Setup) (P : ℕ) : Set Point :=
  {p | -((nodeRadius P:ℤ)*c.f.layers) ≤ p.1}

def adapt (c : Setup) (t : ℕ) (j : Inputs → ℤ) (F : Inputs → β) (ω : Inputs) :=
  F (shift (c.base (finish t (j ω))) ω)

theorem slab_after : slab c P T ⊆ after c P := fun _ h => h.1

theorem before_mono {s : ℕ} (h : s ≤ t) : before c P s ⊆ before c P t :=
  fun _ hp => hp.trans_le (sub_le_sub (mul_le_mul_of_nonneg_right
    (Int.ofNat_le.mpr h) (Int.natCast_nonneg _)) le_rfl)

theorem adapt_measurable (c : Setup) (t : ℕ) {j : Inputs → ℤ} {F : Inputs → β}
    (hj : Measurable j) (hf : Measurable F) : Measurable (adapt c t j F) :=
  measurable_choice (F := fun x => F ∘ shift (c.base (finish t x))) hj
    (fun _ => hf.comp (shift_law c.Λ _).measurable)

theorem translated_indep {G : Inputs → α} {F : Inputs → β}
    (hg : Uses (before c P t) G) (hf : Uses (after c P) F)
    (mg : Measurable G) (mf : Measurable F) (j : ℤ) :
    IndepFun G (F ∘ shift (c.base (finish t j))) (inputs c.Λ) := by
  have hu : Uses (before c P t)ᶜ (F ∘ shift (c.base (finish t j))) := by
    intro ω η he
    apply hf
    intro p hp
    rw [agree_shift]
    apply he
    simp only [Set.mem_compl_iff,before,Set.mem_ofPred_eq,Prod.fst_add,Setup.base,finish]
    exact not_lt.mpr (by
      change -((nodeRadius P:ℤ)*c.f.layers) ≤ p.1 at hp
      omega)
  exact hg.independent hu mg (mf.comp (shift_law c.Λ _).measurable) disjoint_compl_right _

theorem adapt_prod {G : Inputs → α} {F : Inputs → β} {z : α → ℤ}
    (hg : Uses (before c P t) G) (hf : Uses (after c P) F)
    (mg : Measurable G) (mf : Measurable F) (mz : Measurable z) :
    (inputs c.Λ).map (fun ω => (G ω,adapt c t (z ∘ G) F ω)) =
      ((inputs c.Λ).map G).prod ((inputs c.Λ).map F) := by
  let H (j : ℤ) := F ∘ shift (c.base (finish t j))
  have mh (j : ℤ) : Measurable (H j) := mf.comp (shift_law c.Λ _).measurable
  have hh (j : ℤ) : (inputs c.Λ).map (fun ω => (G ω,H j ω)) =
      ((inputs c.Λ).map G).prod ((inputs c.Λ).map F) := by
    have hi := translated_indep hg hf mg mf j
    rw [hi.map_prod_eq_prod_map_map mg.aemeasurable (mh j).aemeasurable]
    unfold H
    rw [← Measure.map_map mf (shift_law c.Λ _).measurable,(shift_law c.Λ _).map_eq]
  ext s hs
  let A (j : ℤ) := s ∩ (z ∘ Prod.fst) ⁻¹' {j}
  have hm (j : ℤ) : MeasurableSet (A j) :=
    hs.inter ((measurableSet_singleton _).preimage (mz.comp measurable_fst))
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij ((show z x.1 = i from hx.2).symm.trans hy.2)
  have he : s = ⋃ j, A j :=
    Set.Subset.antisymm (fun x hx => Set.mem_iUnion.mpr ⟨_,hx,rfl⟩)
      (Set.iUnion_subset fun _ => Set.inter_subset_left)
  rw [he,measure_iUnion hd hm,measure_iUnion hd hm]
  refine tsum_congr fun j => ?_
  rw [← hh j,Measure.map_apply (mg.prodMk (adapt_measurable c _ (mz.comp mg) mf)) (hm j),
    Measure.map_apply (mg.prodMk (mh j)) (hm j)]
  congr 1
  ext ω
  change ((G ω,H (z (G ω)) ω) ∈ s ∧ z (G ω) = j) ↔ ((G ω,H j ω) ∈ s ∧ z (G ω) = j)
  by_cases h : z (G ω) = j <;> simp [h]

theorem adapt_law {j : Inputs → ℤ} {F : Inputs → β}
    (hj : Uses (before c P t) j) (hf : Uses (after c P) F)
    (mj : Measurable j) (mf : Measurable F) :
    (inputs c.Λ).map (adapt c t j F) = (inputs c.Λ).map F := by
  have h := congrArg (Measure.map (Prod.snd : ℤ × β → β))
    (adapt_prod hj hf mj mf measurable_id)
  rw [Measure.map_map measurable_snd (mj.prodMk (adapt_measurable c _ (measurable_id.comp mj) mf)),
    Measure.map_snd_prod,Measure.map_apply mj MeasurableSet.univ,Set.preimage_univ,
    measure_univ,one_smul] at h
  exact h

theorem adapt_indep {G : Inputs → α} {F : Inputs → β} {z : α → ℤ}
    (hg : Uses (before c P t) G) (hf : Uses (after c P) F)
    (mg : Measurable G) (mf : Measurable F) (mz : Measurable z) :
    IndepFun G (adapt c t (z ∘ G) F) (inputs c.Λ) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map mg.aemeasurable
    (adapt_measurable _ _ (mz.comp mg) mf).aemeasurable,adapt_prod hg hf mg mf mz,
    adapt_law (hg.comp z) hf (mz.comp mg) mf]

theorem adapt_ident {j : Inputs → ℤ} {F : Inputs → β}
    (hj : Uses (before c P t) j) (hf : Uses (after c P) F)
    (mj : Measurable j) (mf : Measurable F) :
    IdentDistrib (adapt c t j F) F (inputs c.Λ) (inputs c.Λ) :=
  ⟨(adapt_measurable c _ mj mf).aemeasurable,mf.aemeasurable,adapt_law hj hf mj mf⟩

theorem Policy.extra_uses (a : Policy c P T R) (ht : buffer P ≤ T) :
    Uses (after c P) a.extra := by
  intro ω η he
  rw [Policy.extra,Policy.extra,(a.slab_j.mono slab_after) ω η he]
  apply c.localBudget_uses
  intro p hp
  apply he
  have hd : (buffer P:ℤ)+Junction.radius P ≤ T+(nodeRadius P:ℤ) := by
    unfold nodeRadius Junction.radius
    omega
  have hh := mul_le_mul_of_nonneg_right hd (Int.natCast_nonneg c.f.layers)
  have hx := abs_le.mp hp.1
  simp only [Setup.base,finish,Nat.cast_add,add_mul] at hx hh
  change -((nodeRadius P:ℤ)*c.f.layers) ≤ p.1
  omega

end
end KPZ.Tests
