module

public import KPZ.Independence
public import KPZ.Witness.Ticks

@[expose] public section

namespace KPZ

open MeasureTheory Filter
open scoped NNReal ENNReal Witness
noncomputable section

def grid (τ : ℝ≥0) (n : ℕ) : Measure (Fin n → Slice) :=
  Measure.pi fun _ => clocks τ

instance (τ : ℝ≥0) (n : ℕ) : IsProbabilityMeasure (grid τ n) := by
  unfold grid
  infer_instance

variable {m n : ℕ}

def slices (ω : Fin n → Slice) (B : Box) : List History := List.ofFn fun i => ω i B

def collapse (ω : Fin n → Slice) : Slice := fun B => (slices ω B).flatten

@[simp] theorem slices_length (ω : Fin n → Slice) (B : Box) :
    (slices ω B).length = n := List.length_ofFn

@[simp] theorem slices_append (ω : Fin m → Slice) (ν : Fin n → Slice) (B : Box) :
    slices (Fin.append ω ν) B = slices ω B ++ slices ν B := by
  rw [show slices (Fin.append ω ν) B =
      (List.ofFn (Fin.append ω ν)).map (fun x => x B) by rw [List.map_ofFn]; rfl,
    List.ofFn_fin_append, List.map_append, List.map_ofFn, List.map_ofFn]
  rfl

@[simp] theorem collapse_append (ω : Fin m → Slice) (ν : Fin n → Slice) :
    collapse (Fin.append ω ν) = join (collapse ω,collapse ν) := by
  funext B
  rw [collapse,slices_append,List.flatten_append]
  rfl

theorem append_grid (τ : ℝ≥0) (m n : ℕ) :
    MeasurePreserving (fun p : (Fin m → Slice) × (Fin n → Slice) => Fin.append p.1 p.2)
      ((grid τ m).prod (grid τ n)) (grid τ (m+n)) :=
  Witness.fin_append (clocks τ) m n

theorem grid_eval (τ : ℝ≥0) (i : Fin n) :
    MeasurePreserving (fun ω : Fin n → Slice => ω i) (grid τ n) (clocks τ) :=
  measurePreserving_eval (fun _ : Fin n => clocks τ) i

theorem grid_consistent (τ : ℝ≥0) (n : ℕ) : ∀ᵐ ω ∂grid τ n, ∀ i, Consistent (ω i) :=
  ae_all_iff.mpr fun i => (grid_eval τ i).quasiMeasurePreserving.ae (clocks_consistent τ)

theorem grid_boxes (τ : ℝ≥0) (D : Fin n → Box) :
    MeasurePreserving (fun ω : Fin n → Slice => fun i => ω i (D i))
      (grid τ n) (Measure.pi fun i => historyLaw (D i) τ) :=
  measurePreserving_pi (fun _ => clocks τ) _ (fun i => clocks_in τ (D i))

theorem grid_slices (τ : ℝ≥0) (n : ℕ) (B : Box) :
    MeasurePreserving (fun ω : Fin n → Slice => slices ω B)
      (grid τ n) (Witness.ticks (historyLaw B τ) n) :=
  (Witness.ofFn_ticks _ _).comp (grid_boxes τ (fun _ => B))

theorem historyLaw_zero (B : Box) : historyLaw B 0 = Measure.dirac [] := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [history_integral,lintegral_dirac,tsum_eq_single 0]
  · simp [weight,words]
  · intro n hn
    simp [weight,zero_pow hn]

theorem flatten_ticks (τ : ℝ≥0) (n : ℕ) (B : Box) :
    MeasurePreserving List.flatten (Witness.ticks (historyLaw B τ) n)
      (historyLaw B (n*τ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,historyLaw_zero,Witness.ticks_zero]
    exact ⟨.of_discrete,Measure.map_dirac (f := List.flatten) []⟩
  | succ n ih =>
    have h := (append_historyLaw B τ (n*τ)).comp
      ((MeasurePreserving.id (historyLaw B τ)).prod ih)
    refine ⟨.of_discrete,?_⟩
    rw [← (Witness.cons_ticks (historyLaw B τ) n).map_eq,
      Measure.map_map .of_discrete .of_discrete,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact h.map_eq

theorem collapse_consistent {ω : Fin n → Slice} (h : ∀ i, Consistent (ω i)) :
    Consistent (collapse ω) := by
  intro A B hAB
  unfold collapse slices
  simp_rw [← h _ A B hAB]
  change _ = (List.ofFn (restrict A ∘ fun i => ω i B)).flatten
  rw [← List.map_ofFn (f := fun i => ω i B) (g := restrict A)]
  generalize List.ofFn _ = l
  induction l with
  | nil => rfl
  | cons r l ih => simp [ih]

theorem collapse_grid (τ : ℝ≥0) (n : ℕ) :
    MeasurePreserving collapse (grid τ n) (clocks (n*τ)) := by
  apply clocks_of_views
  · exact (grid_consistent τ n).mono fun _ h => collapse_consistent h
  · exact fun B => (flatten_ticks τ n B).comp (grid_slices τ n B)

end
end KPZ
