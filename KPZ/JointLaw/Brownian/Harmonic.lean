module

public import KPZ.JointLaw.Brownian.Triple

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

def vandermonde (a : ℝ) (x : Tri ℝ) : ℝ :=
  (2*a + x.1 - x.2.1) * (2*a + x.2.1 - x.2.2) * (4*a + x.1 - x.2.2)

@[fun_prop] theorem continuous_vandermonde (a : ℝ) : Continuous (vandermonde a) := by
  unfold vandermonde
  fun_prop

private def alt (c d : ℝ) (w : ℝ × ℝ) :=
  (c+w.1)^2 * (d+w.2) - (c+w.1) * (d+w.2)^2

private theorem alt_mean (t c d : ℝ) :
    Integrable (alt c d) ((normal t).prod (normal t)) ∧
    (∫ w, alt c d w ∂(normal t).prod (normal t)) =
      c^2*d - c*d^2 + (d-c) * (∫ x, x^2 ∂normal t) := by
  have hx : MemLp (fun x : ℝ => x) 2 (normal t) := by
    change MemLp id 2 (normal t)
    simpa [normal] using (memLp_id_gaussianReal (μ := 0) (v := 2*t.toNNReal) 2)
  have hi := hx.integrable (by norm_num)
  have hs (u : ℝ) : MemLp (fun x : ℝ => u+x) 2 (normal t) := (memLp_const u).add hx
  have hu (u : ℝ) := (hs u).integrable (by norm_num)
  have hl (u : ℝ) : (∫ x, u+x ∂normal t) = u := by
    rw [integral_add (integrable_const _) hi,integral_id_gaussianReal,integral_const]
    simp
  have hq (u : ℝ) : (∫ x, (u+x)^2 ∂normal t) = u^2 + ∫ x, x^2 ∂normal t := by
    simp_rw [add_sq]
    erw [integral_add ((integrable_const (u^2)).add (hi.const_mul (2*u))) hx.integrable_sq,
      integral_add (integrable_const _) (hi.const_mul _)]
    rw [integral_const_mul (2*u) (fun x : ℝ => x),integral_id_gaussianReal,integral_const]
    simp
  have h₁ := (hs c).integrable_sq.mul_prod (hu d)
  have h₂ := (hu c).mul_prod (hs d).integrable_sq
  refine ⟨h₁.sub h₂,?_⟩
  unfold alt
  rw [integral_sub h₁ h₂,integral_prod_mul (fun x => (c+x)^2) (fun x => d+x),
    integral_prod_mul (fun x => c+x) (fun x => (d+x)^2),hl,hl,hq,hq]
  ring

theorem harmonic (a t : ℝ) (x : Tri ℝ) :
    Integrable (fun y => vandermonde a (x+y)) (triple (normal t)) ∧
    (∫ y, vandermonde a (x+y) ∂triple (normal t)) = vandermonde a x := by
  let μ := normal t
  let c := 2*a+x.1
  let d := x.2.1
  let e := x.2.2-2*a
  have h₁ : MeasurePreserving (fun y : Tri ℝ => (y.1,y.2.1)) (triple μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).prod measurePreserving_fst
  have h₂ : MeasurePreserving (fun y : Tri ℝ => (y.1,y.2.2)) (triple μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).prod measurePreserving_snd
  have h₃ : MeasurePreserving (@Prod.snd ℝ (ℝ × ℝ)) (triple μ) (μ.prod μ) :=
    measurePreserving_snd
  have hu := h₁.integrable_comp_of_integrable (alt_mean t c d).1
  have hv := h₂.integrable_comp_of_integrable (alt_mean t c e).1
  have hw := h₃.integrable_comp_of_integrable (alt_mean t d e).1
  have hh (u v : ℝ) : Measurable (alt u v) := by unfold alt;fun_prop
  have he (y : Tri ℝ) : vandermonde a (x+y) =
      alt c d (y.1,y.2.1) - alt c e (y.1,y.2.2) + alt d e y.2 := by
    simp only [vandermonde,alt,c,d,e,Prod.fst_add,Prod.snd_add]
    ring
  simp_rw [he]
  refine ⟨(hu.sub hv).add hw,?_⟩
  erw [integral_add (hu.sub hv) hw,integral_sub hu hv]
  simp only [Function.comp_apply]
  rw [Jump.mean_map h₁ (hh c d),Jump.mean_map h₂ (hh c e),Jump.mean_map h₃ (hh d e),
    (alt_mean t c d).2,(alt_mean t c e).2,(alt_mean t d e).2]
  unfold vandermonde c d e
  ring

end
end KPZ.JointLaw.Branch
