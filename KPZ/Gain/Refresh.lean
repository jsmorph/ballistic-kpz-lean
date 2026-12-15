module

public import KPZ.Gain.Codes

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

variable {n N M : ℕ} {K : Type} {s : ℝ≥0}

open Range Fields Calibration Barrier
open CurvatureVariance.Infra.Entropy

variable {L T : ℕ} {P : Partition s K} {u δ α : ℝ}

namespace Coding

variable (c : Coding P N u δ α)

open Decoder

abbrev Pair (n N : ℕ) (K : Type) := Draw n N K × Draw n N K

theorem sample_law (n : ℕ) [Fintype K] :
    MeasurePreserving c.sample (Measure.infinitePi (c.μ n)) (grid s n) :=
  render_law _ _ _

abbrev inputs (n : ℕ) := double (c.μ n)

theorem initial [Fintype K] (n m : ℕ) :
    MeasurePreserving (fun p => c.frame m p.1) (c.inputs n) (grid s n) :=
  (Decoder.frame_law _ _ _ m).comp measurePreserving_fst

theorem renew [Fintype K] (S : Set (Coord n K)) (m : ℕ) :
    MeasurePreserving (fun p => c.frame m (fresh S p)) (c.inputs n) (grid s n) :=
  (Decoder.frame_law _ _ _ m).comp (measurePreserving_splice _ S)

theorem collectively [Fintype K] (S : Set (Coord n K)) :
    MeasurePreserving (fun p => c.sample (fresh S p)) (c.inputs n) (grid s n) :=
  (c.sample_law _).comp (measurePreserving_splice _ S)

structure Reads (x : Draw n N K) : Prop where
  consistent : ∀ i, Consistent (c.sample x i)
  label : ∀ b : Fin n × K, c.code b.2 (c.sample x b.1 (P.box b.2)) = x (.inl b)

variable {c}

theorem reads [Fintype K] (hP : P.Fits L M T) (c : Coding P N u δ α) (n : ℕ) :
    ∀ᵐ x ∂Measure.infinitePi (c.μ n), c.Reads x := by
  filter_upwards [(c.sample_law n).quasiMeasurePreserving.ae (grid_consistent s n),
    unpack_agrees (c.factory n)] with x hx he
  refine ⟨hx,fun b => ?_⟩
  have hb := he b
  rw [factory,c.original] at hb
  unfold sample
  rw [render_box _ _ _ _ _ (k := b.2) (fun z hz => ((hP.mem b.2 z).mp hz).2)]
  exact hb

theorem Reads.inactive [Fintype K] (hP : P.Fits L M T) {x : Draw n N K} (h : c.Reads x)
    {b : Fin n × K} (hb : ¬P.active b.2) : x (.inl b) = c.code b.2 [] := by
  have he : P.box b.2 = ∅ := by ext; simp [hP.mem,hb]
  have hem := (h.consistent b.1 ∅ ∅ Finset.Subset.rfl).symm
  simp [restrict] at hem
  rw [← h.label b,he,hem]

variable (c)

theorem other_row (m : ℕ) {i j : Fin n} {S : Set (Coord n K)}
    (hS : S ⊆ row ⁻¹' {i}) (hji : j ≠ i) (p : Pair n N K) :
    c.frame m (fresh S p) j = c.frame m p.1 j := by
  have hl (k : K) : Sum.inl (j,k) ∉ S := fun h => hji (hS h)
  have hr (k : K) : Sum.inr (j,k) ∉ S := fun h => hji (hS h)
  apply congrArg (relabel _)
  funext B
  apply render_congr
  intro z _
  simp [split,fresh,splice,hl,hr]

theorem same_row {S : Fin n → Set (Coord n K)} (hS : Within S) (i : Fin n)
    (p : Pair n N K) :
    c.sample (fresh (S i) p) i = c.sample (fresh (⋃ j, S j) p) i := by
  have he (a : Coord n K) (ha : row a = i) : a ∈ ⋃ j, S j ↔ a ∈ S i := by
    refine ⟨fun h => ?_,Set.mem_iUnion_of_mem i⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    have hij : row a = j := hS j hj
    rwa [← ha,hij]
  have hx (a : Coord n K) (ha : row a = i) : fresh (S i) p a = fresh (⋃ j, S j) p a := by
    by_cases h : a ∈ S i
    · simp only [fresh,splice,ite_eq_left h,ite_eq_left ((he a ha).mpr h)]
    simp only [fresh,splice,ite_eq_right h,ite_eq_right (mt (he a ha).mp h)]
  funext B
  apply render_congr
  intro z _
  exact Prod.ext (hx _ rfl) (hx _ rfl)

end Coding

end
end KPZ.Gain
