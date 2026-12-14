module

public import KPZ.Intervals.Space
public import KPZ.Intervals.Optimizers

@[expose] public section

namespace KPZ.Intervals

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Equilibrium

variable {π : ProbabilityMeasure Profile} {ω : Slice} {x y : ℤ} {k : ℕ}

/-- Testing against every initial profile determines the kernel. -/
theorem passage_iff_flow (hω : Regular ω) :
    (k : WithBot ℕ) ≤ passageScore y x (reverse ω) ↔
      ∀ f : Profile, f x + (k : ℤ) ≤ flow f ω y := by
  constructor
  · intro h f
    obtain ⟨n,hn,hkn⟩ := score_above h
    exact (add_le_add le_rfl (Int.ofNat_le.mpr hkn)).trans (offer_le_flow hω f hn)
  intro h
  obtain ⟨n,hn⟩ := score_support (hω.2 y)
  let f : Profile := fun i => if i = x then (n : ℤ)+1 else 0
  obtain ⟨u,l,hl,he⟩ := flow_attained hω f y
  have h1 := h f
  rw [he] at h1
  by_cases hu : u = x
  · subst u
    rw [hl]
    have hk : k ≤ l := by omega
    exact WithBot.coe_le_coe.mpr hk
  · have h2 := hn _ _ hl
    simp only [f,hu,ite_true,ite_false] at h1
    omega

theorem SpatialSymmetry.passage_eq (e : SpatialSymmetry) (hω : Regular ω)
    (he : Regular (relabel e.site ω)) (x y : ℤ) :
    passageScore y x (reverse (relabel e.site ω)) =
      passageScore (e.site y) (e.site x) (reverse ω) := by
  apply Reversal.threshold_ext
  intro k
  rw [passage_iff_flow he,passage_iff_flow hω]
  constructor
  · intro h f
    have hs := h (f ∘ e.site)
    rwa [e.flow_eq] at hs
  · intro h f
    let g := f ∘ e.site.symm
    have hf : g ∘ e.site = f := by ext i; simp [g]
    have heq := congrFun (e.flow_eq g ω) y
    rw [hf] at heq
    rw [heq,Function.comp_apply]
    simpa [g] using h g

theorem K_moveSpace (e : SpatialSymmetry) (hπ : StationarySlopes π) (a b : ℝ) :
    ∀ᵐ z ∂joint hπ, ∀ x y, K a b x y (moveSpace e z) = K a b (e.site x) (e.site y) z := by
  filter_upwards [noise_regular hπ a b,
    (moveSpace_law e hπ).quasiMeasurePreserving.ae (noise_regular hπ a b)] with z h he
  exact e.passage_eq h he

theorem K_moveTime (d a b : ℝ) (x y : ℤ) (z : Trajectory) :
    K a b x y (moveTime d z) = K (a+d) (b+d) x y z := rfl

theorem maximizing_moveSpace (e : SpatialSymmetry) (hπ : StationarySlopes π) (a b : ℝ) :
    ∀ᵐ z ∂joint hπ, ∀ x y, Maximizes a b x y (moveSpace e z) ↔
      Maximizes a b (e.site x) (e.site y) z := by
  filter_upwards [H_moveSpace e hπ a,H_moveSpace e hπ b,K_moveSpace e hπ a b]
    with z h1 h2 h3
  intro x y
  unfold Maximizes
  apply exists_congr
  intro k
  rw [h1,h2,h3]
  exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

theorem maximizing_moveTime (hπ : StationarySlopes π) (d a b : ℝ) :
    ∀ᵐ z ∂joint hπ, ∀ x y, Maximizes a b x y (moveTime d z) ↔
      Maximizes (a+d) (b+d) x y z := by
  filter_upwards [H_moveTime hπ d a,H_moveTime hπ d b] with z h1 h2
  intro x y
  unfold Maximizes
  apply exists_congr
  intro k
  rw [h1,h2,K_moveTime,add_sub_add_right_eq_sub]
  exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

end
end KPZ.Intervals
