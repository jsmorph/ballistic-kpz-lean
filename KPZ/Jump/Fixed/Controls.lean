module

public import KPZ.Jump.Fixed.Modulus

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

structure Controls (σ : LineLaw) (ν : FieldLaw) (τ : Time) (u K M : ℝ) : Prop where
  large : 1 ≤ K
  margin : 2*K ≤ M
  small : M ≤ u
  winner : Except (σ.prod ν : Measure Pair) (error u) (Force.Winner τ (M/2))
  capture : ∀ y : ℝ, |y| ≤ K →
    Except (σ.prod ν : Measure Pair) (error u) (Captured τ M y)
  osc : Except (ν : Measure Passage) (error u)
    (Modulus.Endpoints 0 τ.val τ.property M (20*gapSize u) (fluct u))

theorem Controls.size (h : Controls σ ν τ u K M) : 1 ≤ M := by
  linarith only [h.large,h.margin]

theorem Controls.inside (h : Controls σ ν τ u K M) : K ≤ M := by
  linarith only [h.large,h.margin]

theorem Captured.mono (h : Captured τ M y w) (hm : M ≤ R) : Captured τ R y w := by
  obtain ⟨hl,x,hx,he⟩ := h
  exact ⟨hl,x,abs_le.mp ((abs_le.mpr hx).trans hm),he⟩

theorem fixed_law (h : Normalized σ ν) (s t : Time) (hK : 1 ≤ K) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ ∀ D q : ℝ, C ≤ D → p ≤ q →
      ∀ᶠ u : ℝ in atTop, ∀ τ : Time, τ.val ∈ Icc s.val t.val →
        Controls σ ν τ u K (radius D q u) := by
  obtain ⟨C,p,hC,hp,hb⟩ := bound_time h t
  refine ⟨max C (2*K),p,hC.trans (le_max_left _ _),hp,?_⟩
  intro D q hD hq
  have hD' := (le_max_left _ _).trans hD
  have hd := (zero_lt_one.trans_le hC).trans_le hD'
  have hq' := hp.trans hq
  filter_upwards [radius_ge hd hq',radius_le hd q,hb D q hD' hq,oscillation h s t hd hq']
    with u hu hu' hc ho τ hτ
  have hr := ((le_max_right _ _).trans hD).trans hu
  refine ⟨hK,hr,hu',?_,?_,ho (by linarith only [hr,hK]) τ hτ⟩
  · have hw := hc τ hτ.2 0
    rw [abs_zero,zero_add] at hw
    exact hw.imp fun _ hv => hv.winner
  intro y hy
  exact (hc τ hτ.2 y).imp fun _ hv => hv.mono (by linarith only [hr,hy])

theorem controls {P Q : FieldLaw} (hP : Normalized σ P) (hQ : Normalized σ Q)
    (ha : 0 < a) (b : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ u : ℝ in atTop, ∃ M : ℝ, ∀ τ : Time, τ.val ∈ Icc a b →
      Controls σ P τ u K M ∧ Controls σ Q τ u K M := by
  let s : Time := ⟨a,ha⟩
  let t : Time := ⟨max a b,ha.trans_le (le_max_left _ _)⟩
  obtain ⟨C,p,_,_,hc⟩ := fixed_law hP s t hK
  obtain ⟨D,q,_,_,hd⟩ := fixed_law hQ s t hK
  filter_upwards [hc (max C D) (max p q) (le_max_left _ _) (le_max_left _ _),
    hd (max C D) (max p q) (le_max_right _ _) (le_max_right _ _)] with u hu hv
  refine ⟨radius (max C D) (max p q) u,fun τ ht => ?_⟩
  have ht' : τ.val ∈ Icc s.val t.val := ⟨ht.1,ht.2.trans (le_max_right _ _)⟩
  exact ⟨hu τ ht',hv τ ht'⟩

end Fixed

end
end KPZ.Jump
