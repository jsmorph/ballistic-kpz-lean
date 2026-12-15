module

public import KPZ.Jump.Force.Rate

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

namespace Fixed

def Captured (τ : Time) (M y : ℝ) (w : Pair) : Prop :=
  localized τ w ∧ ∃ x ∈ Icc (-M) M, offer τ w y x = Profiles.evolve τ w y

theorem captured (h : Bound canonicalHeight canonicalWidth C p τ u w y)
    (hM : |y|+C*u^p*canonicalWidth τ ≤ M) : Captured τ M y w := by
  obtain ⟨x,hx⟩ := (h.stable.maximizes y).1
  refine ⟨h.stable,x,abs_le.mp ?_,hx⟩
  linarith only [hM,(abs_sub_abs_le_abs_sub x y).trans (h.optimizer hx)]

theorem Captured.winner (h : Captured τ M 0 w) : Force.Winner τ M w := by
  obtain ⟨hl,x,hx,he⟩ := h
  exact ⟨x,abs_le.mpr hx,fun v => ((hl.maximizes 0).2 (mem_range_self v)).trans_eq he.symm⟩

theorem Captured.output (h : Captured τ M y w) {g : Line} {c : ℝ}
    (hg : ∀ x, g x = w.1 x + c) :
    Profiles.evolve τ (g,w.2) y = localOutput τ (-M) M (g,w.2) y := by
  obtain ⟨hl,x,hx,he⟩ := h
  have hs (n : ℕ) (z : ℝ) :
      restricted n τ (g,w.2) z = restricted n τ w z + c :=
    local_shift (by linarith [Nat.cast_nonneg (α := ℝ) n] : -(n:ℝ) ≤ n) τ z (fun a _ => hg a) w.2
  have hl' : localized τ (g,w.2) := by
    intro N
    obtain ⟨m,hm⟩ := hl N
    refine ⟨m,fun n hn z hz => ?_⟩
    rw [hs,hs,hm n hn z hz]
  have h₁ := hl'.maximizes y
  have h₂ := achieved τ (hx.1.trans hx.2) (g,w.2) y
  refine le_antisymm ?_ (h₁.2 (image_subset_range _ _ h₂.1))
  obtain ⟨v,hv⟩ := h₁.1
  refine le_trans ?_ (h₂.2 ⟨x,hx,rfl⟩)
  rw [← hv]
  have hm := ((hl.maximizes y).2 (mem_range_self v)).trans_eq he.symm
  simp only [offer,hg] at hm ⊢
  linarith only [hm]

theorem Captured.base (h : Captured τ M y w) :
    Profiles.evolve τ w y = localOutput τ (-M) M w y :=
  h.output (g := w.1) (c := 0) (fun _ => (add_zero _).symm)

end Fixed

end
end KPZ.Jump
