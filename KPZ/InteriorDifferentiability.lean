module

public import KPZ.FastStrip
public import KPZ.Packing.Mesh
public import KPZ.Records.FreeFast

@[expose] public section

namespace KPZ

open Set
noncomputable section

theorem no_corner {b : ℝ} (hb : |b| < 1) : slopePlus b = slopeMinus b := by
  let K := 100*(1+|slopeMinus b|+|slopePlus b|)
  let p : ℝ := 1/(4*196^16)
  have hK : 100 ≤ K := by
    unfold K
    linarith [abs_nonneg (slopeMinus b),abs_nonneg (slopePlus b)]
  have hp : 0 < p := by unfold p; positivity
  have hp' : p < 1 := by norm_num [p]
  have hs : 196^16*(2*p) < 1 := by norm_num [p]
  exact Records.no_corner hb le_rfl hp hs (Packing.mesh_good hb hK hp hp')
    (fast_strip hb (.inl rfl)) (fast_strip hb (.inr rfl))

/-- Theorem 5.1. -/
theorem interior_differentiability :
    ContDiffOn ℝ 1 profile (Ioo (-1) 1) ∧
    (∀ p : ℝ, IsGreatest ((fun a => profile a + p*a) '' Icc (-1 : ℝ) 1) (tiltSpeed p)) ∧
    ∀ p : ℝ, p ≠ 0 → tiltSpeed 0 < tiltSpeed p :=
  tiltSpeed_of_no_corner fun _ hb => no_corner hb

theorem profile_differentiable {b : ℝ} (hb : |b| < 1) : DifferentiableAt ℝ profile b :=
  (profile_differentiable_iff hb).mpr (no_corner hb)

theorem tiltSpeed_strict {p : ℝ} (hp : p ≠ 0) : speed < tiltSpeed p :=
  tiltSpeed_zero ▸ interior_differentiability.2.2 p hp

end
end KPZ
