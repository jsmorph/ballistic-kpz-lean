module

public import KPZ.Local.Region

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

def project (Λ : ℕ) (S : Set Point) (F : Inputs → ℝ) (ω : Inputs) :=
  ∫ η, F (fill S ω η) ∂inputs Λ

structure Regular (Λ : ℕ) (F : Inputs → ℝ) : Prop where
  meas : Measurable F
  int : Integrable F (inputs Λ)

structure Small (Λ : ℕ) (F : Inputs → ℝ) (b : ℝ) : Prop extends Regular Λ F where
  bound : (∫ ω, |F ω| ∂inputs Λ) ≤ b

variable {Λ : ℕ} {S T U : Set Point} {F G : Inputs → ℝ} {a b : ℝ}

theorem project_uses (Λ : ℕ) (S : Set Point) (F : Inputs → ℝ) : Uses S (project Λ S F) := by
  intro ω η h
  have hv : view S ω = view S η := Prod.ext (funext fun p => (h p.val p.property).1)
    (funext fun p => (h p.val p.property).2)
  simp only [project,fill,hv]

theorem Uses.project_eq (h : Uses S F) (Λ : ℕ) : project Λ S F = F := by
  funext ω
  simp [project,h.fill]

theorem Uses.project_congr (h : Uses S F) (he : ∀ p ∈ S, p ∈ T ↔ p ∈ U) (Λ : ℕ) :
    project Λ T F = project Λ U F := by
  funext ω
  apply integral_congr_ae
  refine ae_of_all _ fun η => h _ _ fun p hp => ?_
  by_cases ht : p ∈ T
  · simp [Agree,fill_eq,ht,(he p hp).mp ht]
  · simp [Agree,fill_eq,ht,mt (he p hp).mpr ht]

theorem Uses.project_disjoint (h : Uses S F) (he : Disjoint S T) (Λ : ℕ) :
    project Λ T F = fun _ => ∫ ω, F ω ∂inputs Λ := by
  funext ω
  apply integral_congr_ae
  exact ae_of_all _ fun η => h _ _ fun p hp =>
    fill_outside (Set.disjoint_left.mp he hp) ω η

theorem project_measurable (Λ : ℕ) (S : Set Point) (h : Measurable F) :
    Measurable (project Λ S F) :=
  (h.comp (fill_law Λ S).measurable).stronglyMeasurable.integral_prod_right'.measurable

namespace Regular

theorem add (h : Regular Λ F) (k : Regular Λ G) : Regular Λ (F+G) :=
  ⟨h.meas.add k.meas,h.int.add k.int⟩

theorem sub (h : Regular Λ F) (k : Regular Λ G) : Regular Λ (F-G) :=
  ⟨h.meas.sub k.meas,h.int.sub k.int⟩

theorem filled (h : Regular Λ F) (S : Set Point) :
    Integrable (fun u : Inputs × Inputs => F (fill S u.1 u.2)) ((inputs Λ).prod (inputs Λ)) :=
  (fill_law Λ S).integrable_comp_of_integrable h.int

theorem projected (h : Regular Λ F) (S : Set Point) : Regular Λ (project Λ S F) :=
  ⟨project_measurable _ _ h.meas,(h.filled S).integral_prod_left⟩

theorem project_sub (h : Regular Λ F) (k : Regular Λ G) (S : Set Point) :
    project Λ S (F-G) =ᵐ[inputs Λ] project Λ S F - project Λ S G := by
  filter_upwards [(h.filled S).prod_right_ae,(k.filled S).prod_right_ae] with ω hf hg
  exact integral_sub hf hg

theorem integral_project (h : Regular Λ F) (S : Set Point) :
    (∫ ω, project Λ S F ω ∂inputs Λ) = ∫ ω, F ω ∂inputs Λ := by
  rw [← integral_preserving (fill_law Λ S) h.meas]
  exact (integral_prod _ (h.filled S)).symm

end Regular

namespace Small

theorem congr (h : Small Λ F b) (he : ∀ ω, F ω = G ω) : Small Λ G b :=
  funext he ▸ h

theorem congr_ae (h : Small Λ F b) (hm : Measurable G) (he : F =ᵐ[inputs Λ] G) :
    Small Λ G b := by
  refine ⟨⟨hm,h.int.congr he⟩,?_⟩
  exact (integral_congr_ae (he.mono fun _ hx => congrArg abs hx.symm)).le.trans h.bound

theorem mono (h : Small Λ F a) (hle : a ≤ b) : Small Λ F b :=
  ⟨h.toRegular,h.bound.trans hle⟩

theorem add (h : Small Λ F a) (k : Small Λ G b) : Small Λ (F+G) (a+b) := by
  refine ⟨h.toRegular.add k.toRegular,?_⟩
  apply (integral_mono (h.int.add k.int).abs (h.int.abs.add k.int.abs)
    (fun x => abs_add_le (F x) (G x))).trans
  simp only [Pi.add_apply]
  rw [integral_add h.int.abs k.int.abs]
  exact add_le_add h.bound k.bound

theorem neg (h : Small Λ F b) : Small Λ (-F) b :=
  ⟨⟨h.meas.neg,h.int.neg⟩,by simpa using h.bound⟩

theorem sub (h : Small Λ F a) (k : Small Λ G b) : Small Λ (F-G) (a+b) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem const_mean (h : Small Λ F b) : Small Λ (fun _ => ∫ ω, F ω ∂inputs Λ) b := by
  refine ⟨⟨measurable_const,integrable_const _⟩,?_⟩
  rw [integral_const,probReal_univ,one_smul]
  exact abs_integral_le_integral_abs.trans h.bound

theorem projected (h : Small Λ F b) (S : Set Point) : Small Λ (project Λ S F) b := by
  have ha : Regular Λ (fun ω => |F ω|) := ⟨continuous_abs.measurable.comp h.meas,h.int.abs⟩
  have hh := h.toRegular.projected S
  refine ⟨hh,?_⟩
  apply (integral_mono hh.int.abs (ha.projected S).int
    (fun _ => abs_integral_le_integral_abs)).trans
  rw [ha.integral_project]
  exact h.bound

end Small

end
end KPZ.Local
