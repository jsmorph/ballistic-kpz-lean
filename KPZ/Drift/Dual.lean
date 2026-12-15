module

public import KPZ.Drift.DualBounds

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
variable {j : ℝ → ℝ} {n m : ℕ}

namespace Parabola

theorem dual (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hd : CostLimit κ d) (hj : LinearCurrent σ ν j) (p : ℝ) :
    IsLUB (range fun z => p*z-d z) (j p) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  constructor
  · rintro _ ⟨z,rfl⟩
    have h := ((ht.const_add 1).mul_const (d z)).const_sub (p*z)
    rw [add_zero,one_mul] at h
    exact le_of_tendsto h (Eventually.mono self_mem_nhdsWithin fun _ he => lower hρ hl hd hj p z he)
  · intro M hM
    have he := (ht.const_mul 2).const_sub 1
    rw [mul_zero,sub_zero] at he
    have hu := he.mul_const p
    have hv := he.mul_const M
    rw [one_mul] at hu hv
    have hc := continuousOn_univ.mp ((means_convex hρ hl hj).continuousOn isOpen_univ)
    apply le_of_tendsto_of_tendsto ((hc.tendsto p).comp hu) hv
    filter_upwards [self_mem_nhdsWithin,
      ht.eventually_le_const (half_pos zero_lt_one)] with ε hε hε'
    exact upper hρ hl hd hj (fun z => hM (mem_range_self z)) hε hε'

theorem support (hd : CostLimit κ d) (z : ℝ) :
    ∃ p : ℝ, ∀ x : ℝ, p*x-d x ≤ p*z-d z := by
  let s (x : ℝ) := (d x-d z)/(x-z)
  let S := s '' Iio z
  have hs : S.Nonempty := (nonempty_Iio (a := z)).image _
  have hu (x : ℝ) (hx : z < x) : s x ∈ upperBounds S := by
    rintro _ ⟨y,hy,rfl⟩
    exact hd.convex.secant_mono (mem_univ z) (mem_univ y) (mem_univ x)
      (ne_of_lt hy) hx.ne' ((lt_trans hy hx).le)
  have hb : BddAbove S := ⟨s (z+1),hu _ (by linarith)⟩
  refine ⟨sSup S,fun x => ?_⟩
  rcases lt_trichotomy x z with hx|rfl|hx
  · have hh := le_csSup hb (show s x ∈ S from ⟨x,hx,rfl⟩)
    rw [show s x = _ from rfl,div_le_iff_of_neg (sub_neg.mpr hx)] at hh
    linarith
  · exact le_rfl
  have hh := csSup_le hs (hu _ hx)
  rw [show s x = _ from rfl,le_div_iff₀ (sub_pos.mpr hx)] at hh
  linarith

theorem conjugate (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hd : CostLimit κ d) (hj : LinearCurrent σ ν j) (z : ℝ) :
    IsGreatest (range fun p => p*z-j p) (d z) := by
  constructor
  · obtain ⟨p,hp⟩ := support hd z
    have hu := dual hρ hl hd hj p
    have he : j p = p*z-d z := le_antisymm (hu.2 (by rintro _ ⟨x,rfl⟩;exact hp x))
      (hu.1 (mem_range_self z))
    exact ⟨p,by dsimp only;linarith⟩
  · rintro _ ⟨p,rfl⟩
    have hh := (dual hρ hl hd hj p).1 (mem_range_self z)
    dsimp only
    linarith

theorem even (hρ : StationarySlopes ρ) (hl : Converges ρ κ A₀ W₀ σ ν)
    (hd : CostLimit κ d) (hj : LinearCurrent σ ν j) (p : ℝ) : j (-p) = j p := by
  have hs (q : ℝ) : j (-q) ≤ j q := by
    apply (dual hρ hl hd hj (-q)).2
    rintro _ ⟨z,rfl⟩
    have h := (dual hρ hl hd hj q).1 (mem_range_self (-z))
    rw [hd.even] at h
    dsimp only
    linarith
  exact le_antisymm (hs p) (by simpa using hs (-p))

end Parabola

end
end KPZ.Drift
