module

public import KPZ.Response.AnnulusSchedule

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open KPZ.Response.Trials
open scoped Classical

namespace Ratio

variable {g : Ratio} {r : ℕ → ℝ≥0} {i x : ℤ} {S : Set ℝ} {B C p Y H ξ : ℝ}
    {m : ℕ} {T : Fin m → Set Input}

def Law (g : Ratio) (C p : ℝ) :=
  ∀ Z : Zone, Z.S.Countable → 1 ≤ Z.n → Z.v-Z.u ≤ Z.n →
    ∀ Y : ℝ, 1 ≤ Y → Except law (C*exp (-Y)) (Z.Control g.ε C p Y)

theorem comparisons (g : Ratio) : ∃ C p, 1 ≤ C ∧ 1 ≤ p ∧ g.Law C p :=
  Zone.controls g.step.pos (g.step.small.trans (by norm_num))

def good (g : Ratio) (S : Set ℝ) (r : ℕ → ℝ≥0) (i x : ℤ) (C p Y : ℝ)
    (T : Fin m → Set Input) (j : Fin m) :=
  {y | y ∈ T j ∧ ∀ k < 3*m, (g.zone S (r k) i x).Control g.ε C p (tilt p Y k (target j)) y}

private def fails (g : Ratio) (S : Set ℝ) (r : ℕ → ℝ≥0) (i x : ℤ) (C p Y : ℝ)
    (T : Fin m → Set Input) (k : Fin (3*m)) (j : Fin m) :=
  {y | ¬ (g.zone S (r k.val) i x).Control g.ε C p (tilt p Y k.val (target j)) y ∨
    k.val = target j ∧ y ∉ T j}

private theorem fails_local (hT : ∀ j, Coarse.Test (frame B (r (target j)) i x) (T j) ξ)
    (k : Fin (3*m)) (j : Fin m) :
    Depends (g.zone S (r k.val) i x).tiles (g.fails S r i x C p Y T k j) := by
  intro y w h
  refine or_congr (not_congr ((Zone.depends _ _ _ _ _) h)) ?_
  by_cases he : k.val = target j
  · rw [and_iff_right he,and_iff_right he]
    rw [he] at h
    exact not_congr ((hT j).support (h.mono frame_tiles))
  simp [he]

private theorem fails_bound (h : g.Law C p) (hC : 1 ≤ C) (hp : 1 ≤ p)
    (hS : S.Countable) (hr : Schedule g r) (hY : 1 ≤ Y)
    (hξ : ξ ≤ C*exp (-Y)) (hT : ∀ j, Coarse.Test (frame B (r (target j)) i x) (T j) ξ)
    (k : Fin (3*m)) (j : Fin m) :
    law.real (g.fails S r i x C p Y T k j) ≤ 2*C*exp (-(tilt p Y k.val (target j))) := by
  let Z := g.zone S (r k.val) i x
  let A := {y | ¬Z.Control g.ε C p (tilt p Y k.val (target j)) y}
  have h₀ : 1 ≤ Z.n := (hr.large _).trans (g.total _)
  have h₁ : law.real A ≤ C*exp (-(tilt p Y k.val (target j))) :=
    h Z hS h₀ (g.horizon _ _ _ _) _ (tilt_ge (zero_lt_one.trans_le hp) hY _ _)
  by_cases he : k.val = target j
  · have h₂ : law.real (T j)ᶜ ≤ C*exp (-(tilt p Y k.val (target j))) := by
      simpa [tilt,offset,he] using (hT j).fail.trans hξ
    exact (measureReal_mono (show g.fails S r i x C p Y T k j ⊆ A ∪ (T j)ᶜ from
      fun _ hy => hy.imp_right And.right)).trans ((measureReal_union_le _ _).trans
        (by linarith only [h₁,h₂]))
  have hs : g.fails S r i x C p Y T k j ⊆ A :=
    fun _ hy => hy.resolve_right fun hf => he hf.1
  exact (measureReal_mono hs).trans (h₁.trans (mul_le_mul_of_nonneg_right
    (by linarith) (exp_pos _).le))

private theorem accept (g : Ratio) (j : Fin m) :
    accepts (g.fails S r i x C p Y T) j = g.good S r i x C p Y T j := by
  ext y
  constructor
  · intro h
    have ht := target_hi j
    exact ⟨by_contra fun hy => h ⟨target j,by omega⟩ (.inr ⟨rfl,hy⟩),
      fun k hk => by_contra fun hy => h ⟨k,hk⟩ (.inl hy)⟩
  rintro ⟨hT,hh⟩ k (hf|hf)
  · exact hf (hh _ k.isLt)
  exact hf.2 hT

/-- The observer at each target scale can require simultaneous shape
bounds on every annulus, with the threshold increasing with distance. -/
theorem frequency (h : g.Law C p) (hC : 1 ≤ C) (hp : 1 ≤ p)
    (b : ℕ) (hb : 0 < b) (hH : 0 < H) :
    ∃ Y ξ : ℝ, 1 ≤ Y ∧ 0 < ξ ∧ ξ ≤ 1 ∧ ∀ {m : ℕ} {S : Set ℝ} {r : ℕ → ℝ≥0},
      S.Countable → Schedule g r → ∀ (i x : ℤ) (B : ℝ) (T : Fin m → Set Input),
        (∀ j, Coarse.Test (frame B (r (target j)) i x) (T j) ξ) →
        law.real (Frequent b (g.good S r i x C p Y T))ᶜ ≤ 2*exp (-H*m) := by
  have hc := zero_lt_one.trans_le hC
  have hp' := zero_lt_one.trans_le hp
  let κ := 2*(b:ℝ)*(3+H)
  have hκ : 0 < κ := by unfold κ; positivity
  have hγ : 0 < log 2 / p := div_pos (log_pos (by norm_num)) hp'
  obtain ⟨Y,hY,he⟩ := Shell.threshold (by positivity : 0 < 2*C) hγ hκ
  let ξ := min 1 (C*exp (-Y))
  refine ⟨Y,ξ,hY,by unfold ξ; positivity,min_le_left _ _,?_⟩
  intro m S r hS hr i x B T hT
  let d (k : Fin (3*m)) (j : Fin m) := offset k.val (target j)
  have hs := hr.parity (S := S) (i := i) (x := x) (m := 3*m)
  have hf (k : Fin (3*m)) (j : Fin m) : law.real (g.fails S r i x C p Y T k j) ≤
      Shell.share (d k j) / Shell.fee κ (d k j) :=
    (fails_bound h hC hp hS hr hY (min_le_right _ _) hT k j).trans (he _)
  have hh := parity_bound hκ (d := d) (fun k => target_injective k.val) hs
    (fails_local hT) hf b hb
  rw [show accepts (g.fails S r i x C p Y T) = g.good S r i x C p Y T from funext (g.accept),
    show ((3*m:ℕ):ℝ)-κ*m/(2*b) = -H*m by
      unfold κ
      push_cast
      field_simp
      ring] at hh
  exact hh

end Ratio

end Annulus

end Coordinates

end Response

end
end KPZ
