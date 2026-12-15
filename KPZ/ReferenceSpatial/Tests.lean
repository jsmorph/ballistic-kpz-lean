module

public import KPZ.ReferenceSpatial.Disjoint
public import KPZ.ReferenceSpatial.Closed

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Spatial Comparison.Endpoint
variable {Q : FieldLaw} {τ : Time} {γ : ProbabilityMeasure Realization} {κ : ℕ → ℕ} {ι : Type} [Fintype ι]
variable {lft rgt : ι → ℝ} {L ε δ : ℝ}

def segment (a b L : ℝ) := Icc (a-L) (b+L)

structure Read (a b : ι → ℝ) (L : ℝ) where
  i : ι
  x : ℝ
  y : ℚ
  start : x ∈ segment (a i) (b i) L
  terminal : (y:ℝ) ∈ segment (a i) (b i) L
  tol : ℝ
  pos : 0 < tol

def Read.agrees (r : Read lft rgt L) (τ : Time) (v : Family ι) :=
  |fieldAt v.1 0 τ.val τ.property r.x r.y -
    fieldAt (v.2 r.i) 0 τ.val τ.property r.x r.y| ≤ 2*r.tol

omit [Fintype ι] in
theorem Read.closed (r : Read lft rgt L) (τ : Time) :
    IsClosed {v | r.agrees τ v} := by
  unfold agrees
  apply isClosed_le _ continuous_const
  exact (Continuous.sub (continuous_fst.eval continuous_const)
    (((continuous_apply r.i).comp continuous_snd).eval continuous_const)).abs

omit [Fintype ι] in
theorem agree_reads (hL : 0 < L) {v : Family ι}
    (he : ∀ r : Read lft rgt L, r.agrees τ v) :
    Agree lft rgt L τ v := by
  intro i y hy x hx
  have hx' : x ∈ segment (lft i) (rgt i) L := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    exact ⟨by linarith only [h₁,hy.1],by linarith only [h₂,hy.2]⟩
  let g (z : ℝ) := fieldAt v.1 0 τ.val τ.property x z -
    fieldAt (v.2 i) 0 τ.val τ.property x z
  have hg : Continuous g := by unfold g fieldAt;fun_prop
  by_contra hn
  have hp : 0 < |g y| := abs_pos.mpr (sub_ne_zero.mpr hn)
  have ho : IsOpen {z : ℝ | 0 < |g z|} := isOpen_lt continuous_const hg.abs
  have h₀ : y ∈ Ioo (lft i-L) (rgt i+L) ∩ {z : ℝ | 0 < |g z|} :=
    ⟨⟨by linarith only [hL,hy.1],by linarith only [hL,hy.2]⟩,hp⟩
  obtain ⟨z,hz,hg'⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open
    (isOpen_Ioo.inter ho) ⟨_,h₀⟩
  have hv : 0 < |g z| := hg'
  have hh : |g z| ≤ 2*(|g z|/4) :=
    he ⟨i,x,z,hx',Ioo_subset_Icc_self hz,|g z|/4,by positivity⟩
  linarith only [hv,hh]

def discrete (τ : Time) (n : ℕ) (x : ℝ) (y : ℚ) (v : Realization) :=
  kernel τ.val y n (v.1 n) (site x n)

def Match (a b : ι → ℝ) (L : ℝ) (τ : Time) (n : ℕ) (w : Ensemble ι) :=
  ∀ i : ι, ∀ x : ℝ, x ∈ segment (a i) (b i) L →
    ∀ y : ℚ, (y:ℝ) ∈ segment (a i) (b i) L →
      discrete τ n x y w.1 = discrete τ n x y (w.2 i)

def project (w : Ensemble ι) : Family ι := (w.1.2,fun i => (w.2 i).2)

omit [Fintype ι] in
@[fun_prop] theorem measurable_project : Measurable (project (ι := ι)) := by
  unfold project;fun_prop

theorem discrete_convergence (h : Coupled Q τ γ κ) (x : ℝ) (y : ℚ)
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, Except (γ : Measure Realization) δ (fun v =>
        |discrete τ (κ n) x y v - fieldAt v.2 0 τ.val τ.property x y| < ε) := by
  have hm (n : ℕ) : Measurable (discrete τ n x y) :=
    (continuous_kernel _ _ _ _).measurable.comp ((measurable_pi_apply n).comp measurable_fst)
  have ht : TendstoInMeasure (γ : Measure Realization) (fun n => discrete τ (κ n) x y)
      atTop (fun v => fieldAt v.2 0 τ.val τ.property x y) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hm (κ n)).aestronglyMeasurable)
      (h.limit.mono (fun _ hv => hv y id (site x ∘ κ) x tendsto_id
        ((site_limit x).comp h.diverges)))
  filter_upwards [(tendstoInMeasure_iff_measureReal_dist.mp ht ε hε).eventually_lt_const hδ]
    with n hn
  simpa only [Comparison.Endpoint.Except,not_lt,Real.dist_eq] using hn.le

end
end KPZ.ReferenceSpatial
