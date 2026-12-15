module

public import KPZ.Stationary.Times

@[expose] public section

namespace KPZ.Stationary

open MeasureTheory ProbabilityTheory Filter Topology Real Set
open Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint
open scoped NNReal ENNReal
noncomputable section

variable {σ ρ ν : LineLaw} {Q : FieldLaw} {τ : Time} {F : Passage} {f g : Line}
  {a b c d x y z v p q s t u ε δ C R : ℝ}

def Maximizer (τ : Time) (f : Line) (F : Passage) (y x : ℝ) : Prop :=
  offer τ (f,F) y x = Profiles.evolve τ (f,F) y

theorem increments (h : Monge F) (hyz : y ≤ z)
    (hf : localized τ (f,F)) (hg : localized τ (g,F))
    (hx : Maximizer τ f F z x) (hu : Maximizer τ g F y u) (hxu : x ≤ u) :
    Profiles.evolve τ (f,F) z - Profiles.evolve τ (f,F) y ≤
      Profiles.evolve τ (g,F) z - Profiles.evolve τ (g,F) y := by
  have hi := (hf.maximizes y).2 (mem_range_self x)
  have hj := (hg.maximizes z).2 (mem_range_self u)
  simp only [Maximizer,offer] at hx hu hi hj
  linarith only [hx,hu,hi,hj,h 0 τ.val τ.property x u y z hxu hyz]

theorem distinguish (hx : |(x-z)/τ.val-p/2| ≤ d)
    (hu : |(u-y)/τ.val-q/2| ≤ d) (hd : 8*d ≤ q-p)
    (hz : z-y ≤ 2*d*τ.val) : x ≤ u := by
  have ht : 0 < τ.val := τ.property
  have h₁ := (div_le_iff₀ ht).mp (sub_le_iff_le_add.mp (abs_le.mp hx).2)
  have h₂ := (le_div_iff₀ ht).mp (le_sub_iff_add_le.mp (abs_le.mp hu).1)
  linarith only [h₁,h₂,hz,mul_le_mul_of_nonneg_right hd ht.le]

theorem concentrate (hε : 0 < ε) (he : ε ≤ 1/8)
    (hd : 0 ≤ d) (hδ : ε*(16+12*(p/2)^2) ≤ d^2)
    {T : ℕ → Time} (ht : Tendsto (fun n => (T n).val) atTop atTop)
    (h : ∀ᶠ n in atTop, Parabola (T n) ε y F) (hf : Sublinear (f - linearDrift p))
    (hl : ∀ τ, localized τ (f,F)) :
    ∀ᶠ n in atTop, ∀ x, Maximizer (T n) f F y x → |(x-y)/(T n).val-p/2| ≤ d := by
  obtain ⟨C,_,hC⟩ := hf ε hε
  filter_upwards [h,ht.eventually_ge_atTop (C/ε),ht.eventually_ge_atTop |y|] with n hn hn' hy x hx
  have hm := (hl (T n)).maximizes y
  have hv := optimizer (p := p) (f := f) (x := x) hn hε.le he hC
    ((div_le_iff₀' hε).mp hn') hy (fun z => (hm.2 (mem_range_self z)).trans_eq hx.symm)
  exact (sq_le_sq.mp (hv.trans hδ)).trans_eq (abs_of_nonneg hd)

theorem localization (h : Free.Coercive ε (Laws.reverseField F)) (hε : 0 < ε)
    (hf : Sublinear (f - linearDrift p)) (τ : Time) : localized τ (f,F) := by
  obtain ⟨B,K,hK,hB⟩ := Drift.linear hf
    (linearDrift_lipschitz (p := p) (A := ⟨|p|,abs_nonneg p⟩) le_rfl)
  rw [sub_add_cancel] at hB
  exact Drift.localize τ h hε hK hB

def aligned (x v : ℝ) := if x < 0 then -v else v

theorem aligned_order (τ : Time) (f g : Line) (F : Passage) (x : ℝ)
    (h : ∀ y ∈ ({0,x} : Set ℝ), ∀ z ∈ ({0,x} : Set ℝ), y ≤ z →
      Profiles.evolve τ (f,F) z - Profiles.evolve τ (f,F) y ≤
        Profiles.evolve τ (g,F) z - Profiles.evolve τ (g,F) y) :
    aligned x (update τ (f,F) x) ≤ aligned x (update τ (g,F) x) := by
  simp only [aligned,update_eval]
  split
  · rename_i hx
    rw [neg_sub,neg_sub]
    exact h x (by simp) 0 (by simp) hx.le
  · rename_i hx
    exact h 0 (by simp) x (by simp) (le_of_not_gt hx)

end
end KPZ.Stationary
