module

public import KPZ.ReferenceCompact.Support
public import KPZ.Reference.Approximation

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}
variable {ι : Type*} {ℓ : Filter ι} {N : ι → ℕ} {Z : ι → Environment}
  {qx : R4up} {V : ι → Vertex} {t₀ t₁ t₂ : ℝ}
variable {γ : ProbabilityMeasure Draw}

theorem coord_half (n : ℕ) (ht : 0 ≤ t₀) : coord n t₀ = (half t₀ n:ℤ) := by
  unfold coord half
  rw [Int.natCast_floor_eq_floor (by positivity),show (n:ℝ)^3/2*t₀ = t₀/2*n^3 by ring]

theorem arc_kernel (z : Environment) (ht : 0 ≤ t₀) (i : ℤ) (y : ℝ) (n : ℕ) :
    arc (coord n 0) (coord n t₀) i (site y n) z / (2*n) =
      Reference.kernel t₀ y n z i := by
  rw [coord_half n ht,show coord n 0 = 0 by simp [coord]]
  simp only [arc,span,sub_zero,Int.toNat_natCast,mul_zero,add_zero,Reference.kernel,
    show advance 0 z = z by funext r;simp [advance],add_comm (site y n)]

theorem Joint.coupled (h : Joint κ Q γ) (τ : Profiles.Time) :
    Reference.Coupled Q τ γ κ := by
  refine ⟨h.diverges,h.lattice,h.landscape,?_⟩
  filter_upwards [h.limit] with w hw y k i r hk hi
  have ha : Approaches atTop κ (fun j => w.1 (κ j)) w.2 := ⟨h.diverges,hw⟩
  have hb := ha.comp hk
  have he := hb.score τ.property (i := i) (j := fun n => site (y:ℝ) ((κ ∘ k) n))
    (x := r) (y := y) hi ((site_limit _).comp hb.scales)
  simp_rw [arc_kernel _ τ.property.le] at he
  exact he

theorem Joint.approximation (h : Joint κ Q γ) : Reference.Approximation Q :=
  fun τ => ⟨γ,κ,h.coupled τ⟩

end
end KPZ.ReferenceCompact
