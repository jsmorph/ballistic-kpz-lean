module

public import KPZ.Drift.ZoomShape
public import KPZ.Drift.ZoomBound

@[expose] public section

namespace KPZ.Drift

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Equilibrium Profiles Comparison.Endpoint Set KPZDirectedLandscape
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ}
  {ν : FieldLaw} {σ : LineLaw} {A₀ W₀ : Curve} {τ : Time} {f g d : Line}
  {a b c C D K L M p q r u x y z δ ε η : ℝ} {A T : ℝ≥0} {w : Pair}

open ProbabilityTheory
variable {V : ℝ≥0}
open Intrinsic
variable {F : Passage} {s t : ℝ}

theorem cover (hc : 0 < c) (L : ℝ) :
    ∃ S : Finset ℝ, ∀ x z r : ℝ, 0 < r → |x-z| ≤ L*r →
      ∃ i ∈ S, |x-(z+i*r)| ≤ c*r := by
  obtain ⟨S,hS⟩ := (isCompact_Icc (a := -L) (b := L)).elim_finite_subcover
    (fun i : ℝ => Metric.ball i c) (fun _ => Metric.isOpen_ball)
    (fun i _ => mem_iUnion.mpr ⟨i,Metric.mem_ball_self hc⟩)
  refine ⟨S,fun x z r hr hx => ?_⟩
  have hy : (x-z)/r ∈ Icc (-L) L := by
    rw [mem_Icc,← abs_le,abs_div,abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hS hy)
  obtain ⟨hi,hb⟩ := mem_iUnion.mp hi
  rw [Metric.mem_ball,Real.dist_eq,div_sub' hr.ne',abs_div,abs_of_pos hr,div_lt_iff₀ hr] at hb
  refine ⟨i,hi,le_trans ?_ hb.le⟩
  exact le_of_eq (by congr 1; ring)

theorem zoom_bounds (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) : CurrentBound (zoomLineLaw V σ) (zoomFieldLaw V ν) := by
  intro A T
  have he := ell_pos hV
  let A' : ℝ≥0 := ⟨ell V,he.le⟩*A
  obtain ⟨C,p,hC,hp,hb⟩ := current hρ hl A' T
  obtain ⟨c,K,hc,_,hK⟩ := (TiltLaw.quadratic hρ hl h hV).2.2.2
  obtain ⟨S,hS⟩ := cover hc (ell V)
  let D := max ((ell V^2)⁻¹*C*K) ((ell V)⁻¹*C*K)
  let L := max 1 (max (S.card*C) D)
  refine ⟨L,p,le_max_left _ _,hp,fun τ ht z u hu => ?_⟩
  have hi := all_except (S := S) (fun i _ =>
    hb τ ht (ell V*z+i*canonicalWidth τ) u hu)
  rw [← mul_assoc] at hi
  apply push_except (hi.mono (mul_le_mul_of_nonneg_right
    (le_max_of_le_right (le_max_left _ _)) (exp_pos _).le))
    (zoomPair_map V σ ν) (zoomPair_embedding hV)
  intro w hw g hg y hy
  have hy' : |ell V*y-ell V*z| ≤ ell V*canonicalWidth τ := by
    rw [← mul_sub,abs_mul,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left hy he.le
  obtain ⟨i,hi,hy''⟩ := hS _ _ _ (canonicalWidth_pos τ) hy'
  rw [unzoom_addDrift hV]
  exact Bound.zoom hV (zero_lt_one.trans_le hC) hu (hK τ).2.1 (hK τ).2.2.2
    (le_max_of_le_right (le_max_right _ _))
    (hw i hi _ (unzoom_lipschitz hV hg) _ (hy''.trans (hK τ).2.2.1))

theorem zoom_normalized (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (h : Brownian.Law σ V) (hV : 0 < V) : Normalized (zoomLineLaw V σ) (zoomFieldLaw V ν) :=
  ⟨zoom_brownian h hV,zoom_limit hl hV,zoom_coercivity hl hV,zoom_shape hρ hl h hV,
    zoom_stationary hρ hl h hV,zoom_current hρ hl h hV,zoom_bounds hρ hl h hV⟩

end
end KPZ.Drift
