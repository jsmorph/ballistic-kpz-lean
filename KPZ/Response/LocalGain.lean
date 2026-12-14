module

public import KPZ.Response.Restricted
public import KPZ.Response.GaussianNorm
public import KPZ.Translation

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Equilibrium
open scoped ENNReal

abbrev sampleLaw (V : ℝ≥0) (t : ℝ≥0) := (walkLaw V).prod (clocks t)

def shiftSample (a : ℤ) : Heights × Slice → Heights × Slice :=
  Prod.map (translate a) (relabel (Equiv.addRight a))

theorem shiftSample_law (V t : ℝ≥0) (a : ℤ) :
    MeasurePreserving (shiftSample a) (sampleLaw V t) (sampleLaw V t) :=
  (translate_law V a).prod (relabel_clocks _ t)

private theorem evolve_translate (a : ℤ) (f : Heights) (r : History) (i : ℤ) :
    evolve 1 (translate a f) (r.map (Equiv.addRight a).symm) i = evolve 1 f r (i+a) := by
  induction r generalizing f with
  | nil => rfl
  | cons j r ih =>
    have he : deposit 1 (translate a f) ((Equiv.addRight a).symm j) =
        translate a (deposit 1 f j) := by
      funext k
      simp only [translate,deposit]
      simp [show j + -a = k ↔ j = k+a by omega,show k-1+a=k+a-1 by omega,
        show k+1+a=k+a+1 by omega]
    change evolve 1 (deposit 1 (translate a f) _) _ _ = evolve 1 (deposit 1 f j) r (i+a)
    rw [he,ih]

theorem evolution_translate (a : ℤ) (f : Heights) (ω : Slice) (i : ℤ) :
    evolution (translate a f) (relabel (Equiv.addRight a) ω) i = evolution f ω (i+a) := by
  unfold evolution relabel
  simp_rw [evolve_translate]
  exact (boxes (Equiv.addRight a)).iSup_comp (g := fun B => evolve 1 f (ω B) (i+a))

theorem gain_translate_ae (μ : Measure Heights) (t : ℝ≥0) (a : ℤ) :
    gain walk t 0 ∘ shiftSample a =ᵐ[μ.prod (clocks t)] gain walk t a := by
  have h := (relabel_clocks (Equiv.addRight a) t).quasiMeasurePreserving.ae (regular_ae t)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with p hp
  have he : (fun i => walk i (translate a p.1)) =
      fun i => translate a (fun j => walk j p.1) i + (-walk a p.1) := by
    funext i
    rw [walk_translate,translate,sub_eq_add_neg]
  simp only [Function.comp_apply,gain,output,shiftSample,Prod.map,walk_zero,sub_zero]
  rw [he,evolution_add _ hp]
  simp only [evolution_translate,zero_add]
  ring

theorem gain_translate (V t : ℝ≥0) (a : ℤ) :
    gain walk t 0 ∘ shiftSample a =ᵐ[sampleLaw V t] gain walk t a :=
  gain_translate_ae (walkLaw V) t a

theorem boxes_window (a : ℤ) (R : ℕ) :
    boxes (Equiv.addRight a) (window 0 R) = window a R := by
  ext i
  simp [boxes,Finset.mem_map_equiv,sub_eq_add_neg]

def localGain (t : ℝ≥0) (R : ℕ) (floor : ℝ) (i : ℤ) (p : Heights × Slice) :=
  restricted t R floor (translate i p.1)
    ((p.2 (window i R)).map (Equiv.addRight i).symm)

@[simp] theorem localGain_zero (t : ℝ≥0) (R : ℕ) (floor : ℝ) (p : Heights × Slice) :
    localGain t R floor 0 p = restricted t R floor p.1 (p.2 (window 0 R)) := by
  have h : translate 0 p.1 = p.1 := by ext i; simp [translate]
  have he : ⇑(Equiv.addRight (0 : ℤ)).symm = id := by
    funext i
    change i + -0 = i
    omega
  rw [localGain,h,he,List.map_id]

theorem localGain_translate (t : ℝ≥0) (R : ℕ) (floor : ℝ) (a : ℤ) :
    localGain t R floor 0 ∘ shiftSample a = localGain t R floor a := by
  funext p
  rw [Function.comp_apply,localGain_zero]
  change restricted t R floor (translate a p.1)
    (relabel (Equiv.addRight a) p.2 (window 0 R)) = _
  rw [relabel,boxes_window]
  rfl

@[fun_prop] theorem measurable_localGain (t : ℝ≥0) (R : ℕ) (floor : ℝ) (a : ℤ) :
    Measurable (localGain t R floor a) := by
  have h : Measurable (fun p : Heights × Slice =>
      (translate a p.1,(p.2 (window a R)).map (Equiv.addRight a).symm)) := by
    have hm : Measurable (List.map (Equiv.addRight a).symm) := .of_discrete
    exact ((translate_law 0 a).measurable.comp measurable_fst).prodMk
      (hm.comp ((measurable_pi_apply _).comp measurable_snd))
  have he : localGain t R floor a =
      (fun p : Heights × History => restricted t R floor p.1 p.2) ∘
        (fun p : Heights × Slice => (translate a p.1,
          (p.2 (window a R)).map (Equiv.addRight a).symm)) := rfl
  rw [he]
  exact (measurable_restricted t R floor).comp h

theorem localGain_mean (V t : ℝ≥0) (R : ℕ) (floor : ℝ) (a : ℤ) :
    (∫ p, localGain t R floor a p ∂sampleLaw V t) =
      ∫ p, localGain t R floor 0 p ∂sampleLaw V t := by
  rw [← localGain_translate t R floor a]
  exact integral_preserving (shiftSample_law V t a) (measurable_localGain _ _ _ _)

theorem localGain_error {V t : ℝ≥0} {R : ℕ} {floor δ : ℝ} {p : ℝ≥0∞}
    (h : NormBound (sampleLaw V t) (gain walk t 0 - localGain t R floor 0) p δ) (a : ℤ) :
    NormBound (sampleLaw V t) (gain walk t a - localGain t R floor a) p δ := by
  apply (h.comp (shiftSample_law V t a)).congr
  rw [← localGain_translate t R floor a]
  filter_upwards [gain_translate V t a] with x hx
  exact congrArg (· - localGain t R floor 0 (shiftSample a x)) hx

end Response

end
end KPZ
