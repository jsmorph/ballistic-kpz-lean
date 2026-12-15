module

public import KPZ.GOE

@[expose] public section

namespace KPZ.GOE

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal
noncomputable section

abbrev ArraySample (m : ℕ) := Index m × Index m → ℝ

variable {m : ℕ}

def fromArray (g : ArraySample m) : Sample m :=
  fun p => if p.val.1 = p.val.2 then √2 * g p else g p

theorem fromArray_law (m : ℕ) :
    MeasurePreserving (fromArray (m := m))
      (Measure.pi fun _ => gaussianReal 0 1) (law m) := by
  have h : MeasurePreserving (fun g : ArraySample m => fun p : Upper m => g p)
      (Measure.pi fun _ => gaussianReal 0 1) (Measure.pi fun _ => gaussianReal 0 1) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd
      (fun _ : Index m × Index m => gaussianReal 0 1) fun p => p.1 ≤ p.2)
  let f := fun (p : Upper m) (x : ℝ) => if p.val.1 = p.val.2 then √2*x else x
  have hf (p : Upper m) : MeasurePreserving (f p) (gaussianReal 0 1)
      (gaussianReal 0 (if p.val.1 = p.val.2 then 2 else 1)) := by
    by_cases hp : p.val.1 = p.val.2
    · simp only [f,hp,ite_true]
      refine ⟨by fun_prop,?_⟩
      rw [gaussianReal_map_const_mul,mul_zero,mul_one]
      congr 1
      apply NNReal.eq
      simp
    · simp only [f,hp,ite_false]
      exact MeasurePreserving.id _
  exact (measurePreserving_pi _ _ hf).comp h

def first (m : ℕ) : Fin (Fintype.card (Index m)) := ⟨0,by simp [Index]⟩

theorem largest_eq (x : Sample m) :
    largest x = (symmetric x).eigenvalues₀ (first m) := by
  apply (largest_isGreatest x).unique
  rw [(symmetric x).spectrum_real_eq_range_eigenvalues]
  constructor
  · let e : Fin (Fintype.card (Index m)) ≃ Index m :=
      Fintype.equivOfCardEq (Fintype.card_fin _)
    exact ⟨e (first m),congrArg (symmetric x).eigenvalues₀ (e.symm_apply_apply _)⟩
  · rintro y ⟨i,rfl⟩
    exact (symmetric x).eigenvalues₀_antitone (Nat.zero_le _)

end
end KPZ.GOE
