module

public import KPZ.ReferenceCompact.Skorokhod
public import KPZ.Geodesics.Grid

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}
variable {ι : Type*} {ℓ : Filter ι} {N : ι → ℕ} {Z : ι → Environment}
  {qx : R4up} {V : ι → Vertex} {t₀ t₁ t₂ : ℝ}

structure Approaches (ℓ : Filter ι) (N : ι → ℕ) (Z : ι → Environment) (F : Passage) : Prop where
  scales : Tendsto N ℓ atTop
  fields : Tendsto (fun t => sample (N t) (Z t)) ℓ (𝓝 F)

theorem Approaches.comp {J : Type*} {ℓ' : Filter J} {f : J → ι}
    (h : Approaches ℓ N Z F) (hf : Tendsto f ℓ' ℓ) :
    Approaches ℓ' (N ∘ f) (Z ∘ f) F :=
  ⟨h.scales.comp hf,h.fields.comp hf⟩

theorem stamp (s : ℝ) :
    Tendsto (fun n : ℕ => (coord n s : ℝ)/((n:ℝ)^3/2)) atTop (𝓝 s) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^3/2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num)
  simpa only [coord,mul_comm s] using Geodesics.round_tendsto ht s

theorem rounded_limit (x : R4up) :
    Tendsto (fun n : ℕ => grid n (rounded n x)) atTop (𝓝 x.val) :=
  (site_limit _).prodMk_nhds ((stamp _).prodMk_nhds
    ((site_limit _).prodMk_nhds (stamp _)))

theorem valid_eventually (x : R4up) :
    ∀ᶠ n : ℕ in atTop, ∃ K, Within K n (rounded n x) := by
  obtain ⟨K,_,h⟩ := corners (isCompact_singleton (x := x)) (singleton_nonempty _)
  filter_upwards [h] with n hn
  exact ⟨K,hn.2 _ (mem_singleton _) _ (rounded_corner _ _)⟩

theorem Approaches.eval (h : Approaches ℓ N Z F)
    (hv : Tendsto (fun t => grid (N t) (V t)) ℓ (𝓝 qx.val)) :
    Tendsto (fun t => scaled (N t) (V t) (Z t)) ℓ (𝓝 (F qx)) := by
  let y (t : ι) : R4up :=
    if hh : (grid (N t) (V t)).2.1 < (grid (N t) (V t)).2.2.2 then
      ⟨grid (N t) (V t),hh⟩ else qx
  have he := hv.snd_nhds.fst_nhds.eventually_lt hv.snd_nhds.snd_nhds.snd_nhds qx.property
  have ht : Tendsto y ℓ (𝓝 qx) := by
    apply tendsto_subtype_rng.mpr
    apply hv.congr'
    filter_upwards [he] with t hh
    simp [y,hh]
  apply (h.fields.eval ht).congr'
  filter_upwards [he,h.scales.eventually_gt_atTop 0] with t hh hn
  exact sample_grid hn (by simp [y,hh]) _

theorem Approaches.read (h : Approaches ℓ N Z F) (x : R4up) :
    Tendsto (fun t => scaled (N t) (rounded (N t) x) (Z t)) ℓ (𝓝 (F x)) :=
  h.eval ((rounded_limit x).comp h.scales)

theorem Approaches.score (h : Approaches ℓ N Z F) (ht : t₀ < t₁) {i j : ι → ℤ}
    (hi : Tendsto (fun t => (i t:ℝ)/(N t:ℝ)^2) ℓ (𝓝 x))
    (hj : Tendsto (fun t => (j t:ℝ)/(N t:ℝ)^2) ℓ (𝓝 y)) :
    Tendsto (fun t => arc (coord (N t) t₀) (coord (N t) t₁) (i t) (j t) (Z t)/(2*(N t:ℝ)))
      ℓ (𝓝 (fieldAt F t₀ t₁ ht x y)) :=
  h.eval (qx := ⟨(x,t₀,y,t₁),ht⟩)
    (V := fun t => (i t,coord (N t) t₀,j t,coord (N t) t₁))
    (hi.prodMk_nhds (((stamp _).comp h.scales).prodMk_nhds
      (hj.prodMk_nhds ((stamp _).comp h.scales))))

end
end KPZ.ReferenceCompact
