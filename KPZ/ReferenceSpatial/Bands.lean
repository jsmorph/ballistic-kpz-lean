module

public import KPZ.ReferenceSpatial.Planar
public import KPZ.ReferenceSpatial.Transfer

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Spatial Comparison.Endpoint
variable {Q : FieldLaw} {τ : Time} {γ : ProbabilityMeasure Realization} {ι : Type} [Fintype ι]
variable {lft rgt : ι → ℝ} {L ε δ : ℝ}

def axis (n : ℕ) (p : Site) := (2*(p.2:ℝ)-((p.1:ℝ)+1))/(2*(n:ℝ)^2)

def tube (n : ℕ) (a b L B : ℝ) :=
  band (site (a-L) n) (site (b+L) n) (B*(n:ℝ)^2)

theorem site_mono (n : ℕ) {x y : ℝ} (h : x ≤ y) : site x n ≤ site y n :=
  Int.floor_mono (mul_le_mul_of_nonneg_right h (by positivity))

theorem tube_inside {p : Site} (hn : 0 < n) (hw : 1 ≤ canonicalWidth τ*n^2)
    (hB : 0 ≤ B) (hR : L+B+canonicalWidth τ ≤ R*canonicalWidth τ)
    (hp : p ∈ tube n a b L B) :
    axis n p ∈ enlarged τ R a b := by
  have hi := Int.lt_floor_add_one ((a-L)*(n:ℝ)^2)
  have hj := Int.floor_le ((b+L)*(n:ℝ)^2)
  have hr := mul_le_mul_of_nonneg_right hR (sq_nonneg (n:ℝ))
  have hb : 0 ≤ B*n^2 := by positivity
  have hd : 0 < 2*(n:ℝ)^2 := by positivity
  unfold tube band site at hp
  rw [mem_ofPred_eq] at hp
  rw [enlarged,mem_Icc,axis,le_div_iff₀ hd,div_le_iff₀ hd]
  exact ⟨by linarith only [hi,hr,hb,hw,hp.1],by linarith only [hj,hr,hb,hw,hp.2]⟩

omit [Fintype ι] in
theorem tubes_disjoint (hn : 0 < n) (hw : 1 ≤ canonicalWidth τ*n^2)
    (hB : 0 ≤ B) (hR : L+B+canonicalWidth τ ≤ R*canonicalWidth τ)
    (hd : Separated τ R lft rgt) :
    Pairwise (fun i j => Disjoint (tube n (lft i) (rgt i) L B)
      (tube n (lft j) (rgt j) L B)) :=
  fun _ _ hij => disjoint_left.mpr fun _ hp hq => disjoint_left.mp (hd hij)
    (tube_inside hn hw hB hR hp) (tube_inside hn hw hB hR hq)

theorem sites_fit (τ : Time) (a b L : ℝ) :
    ∀ᶠ n in atTop, site (b+L) n ≤ site (a-L) n + (half τ.val n:ℤ) := by
  filter_upwards [reachable τ.property (a-L) (b+L)] with n hn
  exact hn.2

def Guards (τ : Time) (n : ℕ) (a b L B : ℝ) (z : Environment) :=
  Confined (site (a-L) n) (half τ.val n) (B*(n:ℝ)^2) z ∧
  Confined (site (b+L) n) (half τ.val n) (B*(n:ℝ)^2) z

theorem kernel_match
    (hf : site (b+L) n ≤ site (a-L) n + (half τ.val n:ℤ))
    (h₁ : Guards τ n a b L B z) (h₂ : Guards τ n a b L B z')
    (he : ∀ p ∈ tube n a b L B, z p.1 p.2 = z' p.1 p.2)
    (hx : x ∈ segment a b L) (hy : y ∈ segment a b L) :
    kernel τ.val y n z (site x n) = kernel τ.val y n z' (site x n) := by
  unfold Reference.kernel
  rw [point_eq h₁.1 h₁.2 h₂.1 h₂.2 (site_mono n hx.1)
    (site_mono n hx.2) (site_mono n hy.1) (site_mono n hy.2) hf he]

end
end KPZ.ReferenceSpatial
