module

public import KPZ.Local.Projection

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road ProbabilityTheory
open scoped Classical

/-- A calculation can use the private inputs everywhere and the environment on S. -/
def UsesBits {α : Type*} (S : Set Point) (F : Inputs → α) : Prop :=
  ∀ ω η, ω.2 = η.2 → (∀ p ∈ S, bit p ω = bit p η) → F ω = F η

def replaceBits (S : Set Point) (ω η : Inputs) : Inputs :=
  (fun j x => if (j,x) ∈ S then ω.1 j x else η.1 j x,ω.2)

def common (Λ : ℕ) (S : Set Point) (F : Inputs → ℝ) (ω : Inputs) :=
  ∫ η, F (replaceBits S ω η) ∂inputs Λ

variable {Λ : ℕ} {S T U : Set Point} {F D : Inputs → ℝ} {b : ℝ}

@[simp] theorem replaceBits_self (S : Set Point) (ω : Inputs) : replaceBits S ω ω = ω := by
  simp [replaceBits]

theorem replaceBits_law (Λ : ℕ) (S : Set Point) :
    MeasurePreserving (Function.uncurry (replaceBits S)) ((inputs Λ).prod (inputs Λ)) (inputs Λ) := by
  let X (ω : Inputs) := ((fun p : S => bit p.val ω),ω.2)
  let Y (ω : Inputs) := fun p : ↥(Sᶜ) => bit p.val ω
  let Z (q : ((S → Bool) × Labels) × (↥(Sᶜ) → Bool)) : Inputs :=
    (fun j x => if h : (j,x) ∈ S then q.1.1 ⟨(j,x),h⟩ else q.2 ⟨(j,x),h⟩,q.1.2)
  have hx : Measurable X := by unfold X; fun_prop
  have hy : Measurable Y := by unfold Y; fun_prop
  have hz : Measurable Z := by
    refine Measurable.prodMk (Measurable.of_eval fun j => Measurable.of_eval fun x => ?_)
      (by fun_prop)
    split <;> fun_prop
  have hi : IndepFun X Y (inputs Λ) := by
    have hb := (world_independent Λ).indepFun_set S Sᶜ disjoint_compl_right (fun _ => by fun_prop)
    have hp := independent_products hb (indepFun_const_right (μ := labels) id false)
      (by fun_prop) (by fun_prop) measurable_id measurable_const
    exact hp.comp measurable_id measurable_fst
  have he : Function.uncurry (replaceBits S) = Z ∘ Prod.map X Y := by
    funext u
    simp [Function.uncurry,replaceBits,Z,X,Y,bit]
  rw [he]
  refine ⟨hz.comp (hx.prodMap hy),?_⟩
  rw [← Measure.map_map hz (hx.prodMap hy),← Measure.map_prod_map _ _ hx hy,
    ← hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable,Measure.map_map hz (hx.prodMk hy)]
  have he' : Z ∘ (fun ω => (X ω,Y ω)) = id := by
    funext ω
    exact (congrFun he (ω,ω)).symm.trans (replaceBits_self _ _)
  rw [he',Measure.map_id]

theorem common_bits (Λ : ℕ) (S : Set Point) (F : Inputs → ℝ) : UsesBits S (common Λ S F) := by
  intro ω η hl hb
  refine integral_congr_ae (ae_of_all _ fun ξ => congrArg F (Prod.ext ?_ hl))
  funext j x
  simp only [replaceBits]
  split
  · exact hb (j,x) ‹_›
  rfl

theorem Uses.common_uses (h : Uses T F) (Λ : ℕ) (S : Set Point) : Uses T (common Λ S F) := by
  intro ω η he
  refine integral_congr_ae (ae_of_all _ fun ξ => h _ _ fun p hp => ?_)
  refine ⟨?_,(he p hp).2⟩
  simp only [replaceBits,Prod.mk.eta]
  split
  · exact (he p hp).1
  rfl

theorem Uses.common_inter (h : Uses T F) (Λ : ℕ) (S : Set Point) :
    common Λ (S ∪ Tᶜ) F = common Λ S F := by
  funext ω
  refine integral_congr_ae (ae_of_all _ fun η => h _ _ fun p hp => ?_)
  simp [replaceBits,Agree,hp]

theorem Regular.replaced (h : Regular Λ F) (S : Set Point) :
    Integrable (fun u : Inputs × Inputs => F (replaceBits S u.1 u.2)) ((inputs Λ).prod (inputs Λ)) :=
  (replaceBits_law Λ S).integrable_comp_of_integrable h.int

theorem Regular.common (h : Regular Λ F) (S : Set Point) : Regular Λ (Local.common Λ S F) :=
  ⟨(h.meas.comp (replaceBits_law Λ S).measurable).stronglyMeasurable.integral_prod_right'.measurable,
    (h.replaced S).integral_prod_left⟩

theorem Small.common (h : Small Λ F b) (S : Set Point) : Small Λ (Local.common Λ S F) b := by
  have ha : Regular Λ (fun ω => |F ω|) := ⟨continuous_abs.measurable.comp h.meas,h.int.abs⟩
  have hh := h.toRegular.common S
  refine ⟨hh,?_⟩
  apply (integral_mono hh.int.abs (ha.common S).int
    (fun _ => abs_integral_le_integral_abs)).trans
  unfold Local.common
  rw [← integral_prod _ (ha.replaced S)]
  exact (integral_preserving (replaceBits_law Λ S) ha.meas).le.trans h.bound

theorem common_error (h : Regular Λ F) (hu : Uses T F) (hd : Small Λ D b)
    (he : UsesBits (S ∪ Tᶜ) (F-D)) : Small Λ (F - common Λ S F) (2*b) := by
  let U := S ∪ Tᶜ
  rw [← hu.common_inter, two_mul]
  refine (hd.sub (hd.common U)).congr_ae (h.sub (h.common U)).meas ?_
  filter_upwards [(hd.toRegular.replaced U).prod_right_ae,(h.replaced U).prod_right_ae]
    with ω hd' hf'
  have hx : (∫ η, (F-D) (replaceBits U ω η) ∂inputs Λ) = (F-D) ω := by
    have he' (η : Inputs) : (F-D) (replaceBits U ω η) = (F-D) ω :=
      he _ _ rfl fun p hp => by simp only [bit,replaceBits,U,Prod.mk.eta,ite_eq_left hp]
    simp [he']
  simp only [Pi.sub_apply] at hx ⊢
  rw [integral_sub hf' hd'] at hx
  change D ω - (∫ η, D (replaceBits U ω η) ∂inputs Λ) =
    F ω - (∫ η, F (replaceBits U ω η) ∂inputs Λ)
  linarith

theorem UsesBits.common_eq (h : UsesBits S F) (Λ : ℕ) : common Λ S F = F := by
  funext ω
  have he (η : Inputs) : F (replaceBits S ω η) = F ω :=
    h _ _ rfl fun p hp => by simp [bit,replaceBits,hp]
  simp [common,he]

theorem common_translate (h : Measurable F) (Λ : ℕ) (a : Point)
    (hs : ∀ p, p ∈ T ↔ p+a ∈ S) (ω : Inputs) :
    common Λ T F (shift a ω) = common Λ S (F ∘ shift a) ω := by
  have hm : Measurable (fun η => F (replaceBits T (shift a ω) η)) :=
    h.comp ((replaceBits_law Λ T).measurable.comp (measurable_const.prodMk measurable_id))
  unfold common
  rw [← integral_preserving (shift_law Λ a) hm]
  refine integral_congr_ae (ae_of_all _ fun η => congrArg F (Prod.ext ?_ rfl))
  funext j x
  simp only [replaceBits,hs]
  rfl

theorem common_reflect (h : Measurable F) (Λ : ℕ)
    (hs : ∀ p, p ∈ T ↔ mirror p ∈ S) (ω : Inputs) :
    common Λ T F (flip ω) = common Λ S (F ∘ flip) ω := by
  have hm : Measurable (fun η => F (replaceBits T (flip ω) η)) :=
    h.comp ((replaceBits_law Λ T).measurable.comp (measurable_const.prodMk measurable_id))
  unfold common
  rw [← integral_preserving (flip_law Λ) hm]
  refine integral_congr_ae (ae_of_all _ fun η => congrArg F (Prod.ext ?_ rfl))
  funext j x
  simp only [replaceBits,hs]
  rfl

end
end KPZ.Local
