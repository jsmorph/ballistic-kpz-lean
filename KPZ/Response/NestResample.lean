module

public import KPZ.Response.NestPair
public import KPZ.NestReplace.Theorem

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Nest

open Coarse
open scoped ENNReal Classical

open Geometry Calibration

variable {μ : Modulus} {d : Bounds μ} {c : Center} {z : Tile} {N r : ℝ≥0} {T : Set ℝ}
    {x y : Input} {a b : ℝ} {Q K τ : ℝ} {i j : ℤ} {w : List Move}
variable {J : Prizes} {e : Ends} {f : Experiment} {S : Set ℝ}

def Replaced (d : Bounds μ) (z : Tile) (N r : ℝ≥0) (T : Set ℝ)
    (f : Experiment) (x y : Input) :=
  ∀ ⦃J⦄, J = f.A ∨ J = f.B → ∃ e, Replacement (frame d.Q r z) T
    (left r z) (right r z) (d.H*beta r) (frame d.Q r z).D x y (Annulus.objective J N) e

theorem EndsNear.new_witness (h : EndsNear d c z N r x (Annulus.objective J N) e)
    (hz : Nearby d.Q c z N r T) (hy : Clear μ d.K τ c N r T y) (hs : S ⊆ T)
    (hr : Replacement (frame d.Q r z) T (left r z) (right r z) (d.H*beta r)
      (frame d.Q r z).D x y (Annulus.objective J N) e) :
    Coarse.Witness (frame d.Q r z) S y (d.C*beta (6*r)) (Annulus.objective J N) e := by
  refine ⟨h.start,?_,?_,h.finish,?_,fun a ha => h.links hz hy a (hs ha)⟩
  · rw [← hr.same hz.ready.initial hz.ready.start hz.ready.lo (.inl hr.low)]
    exact h.front
  · rw [← hr.same hz.ready.finish hz.ready.terminal hz.ready.hi (.inr hr.high)]
    exact h.back
  apply hr.upper.trans
  have hC := mul_nonneg (zero_le_one.trans d.probe) (beta_pos (6*r)).le
  linarith only [d.scale hz.pos,hC]

theorem Paired.resample (h : Paired d c z N r x f) (hz : Nearby d.Q c z N r T)
    (hs : S ⊆ T) (hx : Clear μ d.K τ c N r T x) (hy : Clear μ d.K τ c N r T y)
    (he : Set.EqOn x y (box d.Q r z)ᶜ) :
    Replaced d z N r T f x y ∧ y ∈ Event (frame d.Q r z) S (d.C*beta (6*r))
      (Annulus.objective f.A N) (Annulus.objective f.B N) := by
  obtain ⟨e,g,h₁,h₂,h₃⟩ := h
  have h₄ := h₁.replacement hz hx hy he
  have h₅ := h₂.replacement hz hx hy he
  constructor
  · rintro J (rfl|rfl)
    · exact ⟨_,h₄⟩
    exact ⟨_,h₅⟩
  refine ⟨e,g,h₁.new_witness hz hy hs h₄,h₂.new_witness hz hy hs h₅,?_⟩
  rw [← h₄.same hz.ready.initial hz.ready.start hz.ready.lo (.inl h₄.low)]
  exact h₃

theorem regular_prob {W : Set Tile} {R : Set Input}
    (h : law.real Rᶜ ≤ 1/10) (hd : Depends W R)
    (hu : law.real {z | ¬ Clear μ K τ c N r T (fill W x z)} ≤ 1/8)
    {E : Set Input} (he : MeasurableSet E)
    (ha : ∀ y, Set.EqOn x y Wᶜ → Clear μ K τ c N r T y → y ∈ R → y ∈ E) :
    x ∈ likely W E (1/2) := by
  let U := {z | fill W x z ∈ E}
  have hm : MeasurableSet U := he.preimage (fill_measurable W measurable_const measurable_id)
  have hs : Uᶜ ⊆ Rᶜ ∪ {z | ¬ Clear μ K τ c N r T (fill W x z)} := by
    intro z hz
    exact or_iff_not_imp_left.mpr fun hr hg => hz (ha _ (fill_eqOn_compl W x z).symm hg
      ((hd (fill_eqOn W x z)).mpr (of_not_not hr)))
  have hi := (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add h hu))
  rw [probReal_compl_eq_one_sub hm] at hi
  have h₁ : (1/2:ℝ) ≤ law.real U := by linarith only [hi]
  have h₂ := ENNReal.ofReal_le_ofReal h₁
  rw [ofReal_measureReal,ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat] at h₂
  exact h₂

theorem probe_likely {M : ℝ≥0∞} (g : ProbeGrid d.Q d.C r N f M)
    (hz : z ∈ g.centers) (hnear : Nearby d.Q c z N r T)
    (hs : g.S ⊆ T) (hx : Usable μ d.K τ c N r T (box d.Q r z) x)
    (hp : Paired d c z N r x f) {E : Set Input} (he : MeasurableSet E)
    (ha : ∀ y, Replaced d z N r T f x y → y ∈ E) :
    x ∈ likely (box d.Q r z) (E ∩ probe d.Q d.C r N f g.S g.T z) (1/2) := by
  have ht := g.test _ hz
  apply regular_prob ht.fail (ht.support.mono (g.tiles _ hz)) hx.error
    (he.inter (g.measurable _ hz))
  intro y hy hh hg
  obtain ⟨hr,he'⟩ := hp.resample hnear hs hx.old hh hy
  exact ⟨ha _ hr,he',hg⟩

end Nest

end Coordinates

end Response

end
end KPZ
