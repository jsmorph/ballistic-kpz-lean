module

public import KPZ.Mixing.Pair

@[expose] public section

namespace KPZ.Mixing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium Profiles Real ProbabilityTheory
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open scoped Intrinsic

variable {ρ : ProbabilityMeasure Profile} {κ : ℕ → ℕ} {A W : Curve} {σ : LineLaw} {ν : FieldLaw}
  {t a b r : ℝ}

private def evaluate : C((ℝ × ℝ × ℝ × ℝ) × Line, ℝ × ℝ) where
  toFun p := (p.1.2.2.2 * gap p.1.1 (p.1.1 + p.1.2.2.1) p.2,
    p.1.2.2.2 * gap p.1.2.1 (p.1.2.1 + p.1.2.2.1) p.2)
  continuous_toFun := by
    unfold gap
    fun_prop

def incrementOnGrid (ρ : ProbabilityMeasure Profile) (n : ℕ) (t a : ℝ) :=
  discrete ρ (length n t) (position n a)

theorem transfer (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν) (ht : 0 < t)
    (a b : ℝ) {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) :
    Tendsto (fun j => ∫ w, g (incrementOnGrid ρ (κ j) t a w,incrementOnGrid ρ (κ j) t b w)
        ∂(ρ : Measure Profile)) atTop
      (𝓝 (∫ f, g (normal σ t a f,normal σ t b f) ∂(σ : Measure Line))) := by
  have hz := (hl.point a).prodMk_nhds ((hl.point b).prodMk_nhds
    ((grid_length hl ht).prodMk_nhds (grid_norm hρ hl ht)))
  have he := (moving hl.profile (fun _ => scaled_law _ _) evaluate hz).continuous_comp hg
  apply (weak_mean (C := 1) he ?_).congr'
  · filter_upwards [hl.positive] with j hj
    simp only [Function.comp_apply,evaluate,ContinuousMap.coe_mk,grid_at hj,incrementOnGrid]
  apply Eventually.of_forall
  intro j
  have hm := he.1 j
  let F := fun w => g (evaluate
    ((Profiles.point (κ j) a, Profiles.point (κ j) b,
      (length (κ j) t:ℝ)/spatialWidth (κ j), beta (κ j)/c ρ (length (κ j) t)),scaled (κ j) w))
  have hF : ∀ w, |F w| ≤ 1 := fun _ => hb _
  have hG (w) : F w ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hF w) 2
  have hi : Integrable (fun w => F w ^ 2) (ρ : Measure Profile) :=
    (integrable_const (1:ℝ)).mono' (hm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hG w)
  exact ⟨hi,by simpa using integral_mono hi (integrable_const (1:ℝ)) hG⟩

theorem transfer_error (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν) (ht : 0 < t)
    (a b : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) :
    Tendsto (fun j => pairError (ρ : Measure Profile) (g ∘ incrementOnGrid ρ (κ j) t a)
        (g ∘ incrementOnGrid ρ (κ j) t b)) atTop
      (𝓝 (pairError (σ : Measure Line) (g ∘ normal σ t a) (g ∘ normal σ t b))) := by
  have h := transfer hρ hl ht a b (g := fun p => g p.1*g p.2)
    ((hg.comp continuous_fst).mul (hg.comp continuous_snd)) (fun p => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hb _))
  have h₁ := transfer hρ hl ht a b (g := fun p => g p.1) (hg.comp continuous_fst) (fun _ => hb _)
  have h₂ := transfer hρ hl ht a b (g := fun p => g p.2) (hg.comp continuous_snd) (fun _ => hb _)
  exact (h.sub (h₁.mul h₂)).abs


def LimitMixing (σ : LineLaw) : Prop :=
  ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ t : ℝ, 0 < t → ∀ r : ℝ, 1 ≤ r →
    ∀ a b : ℝ, r*t < |a-b| → ∀ g : ℝ → ℝ,
    (∀ z, |g z| ≤ 1) → LipschitzWith 1 g →
      |covariance (g ∘ normal σ t a) (g ∘ normal σ t b) (σ : Measure Line)| ≤
        C * (1/r)^η

theorem limit_mixing (hρ : StationarySlopes ρ) (hl : Converges ρ κ A W σ ν) :
    LimitMixing σ := by
  obtain ⟨C,η,hC,hη,h⟩ := pair_bound hρ
  refine ⟨C,η,hC,hη,fun t ht r hr a b hab g hg hg' => ?_⟩
  have hi (x : ℝ) : MemLp (g ∘ normal σ t x) 2 (σ : Measure Line) :=
    MemLp.of_bound (hg'.continuous.comp (continuous_normal _ _ _)).aestronglyMeasurable
      1 (ae_of_all _ fun f => by rw [Real.norm_eq_abs]; exact hg _)
  rw [covariance_eq_sub (hi a) (hi b)]
  apply le_of_tendsto (transfer_error hρ hl ht a b hg'.continuous hg)
  filter_upwards [separated hl ht hab] with j hj using h _ hj.1 _ hr _ _ hj.2 g hg hg'

end
end KPZ.Mixing
