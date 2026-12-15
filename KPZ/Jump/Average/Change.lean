module

public import KPZ.Jump.Average.Geometry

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

namespace Average

open Fixed

variable {P Q₀ : FieldLaw} {ρ : ProbabilityMeasure ℝ} {μ μ' : Measure Duo}
    {S T₀ : Set ℝ} {θ : Params}

theorem Cut.change (h : Cut M d x S) (hδ : 0 ≤ δ)
    (hf : Osc (M+2) d δ f) (hg : ∀ v ∈ Icc (-M) M, |f v-g v| ≤ 3*δ)
    (hF : Modulus.Endpoints 0 τ.val τ.property M (20*d) δ F) (hy : |y| ≤ M) :
    |value τ (Icc (-M) M) (f,F) y - value τ S (f,F) y| ≤ 2*δ ∧
    (value τ (Icc (-M) M) (f,F) y ≠ value τ S (f,F) y →
      Competitive M (10*δ) x τ y (g,F)) := by
  have hM := h.size
  have hp : IsGreatest (offer τ (f,F) y '' Icc (-M) M) (value τ (Icc (-M) M) (f,F) y) :=
    achieved τ (by linarith) _ _
  have hq := value_max τ h.compact h.nonempty (f,F) y
  have hl := hp.2 (image_mono h.sub hq.1)
  by_cases he : value τ (Icc (-M) M) (f,F) y = value τ S (f,F) y
  · exact ⟨by rw [he,sub_self,abs_zero];linarith,fun hn => (hn he).elim⟩
  obtain ⟨v,hv,he'⟩ := hp.1
  have hn : v ∉ S := fun hmem => he (le_antisymm
    (he'.symm.trans_le (hq.2 ⟨v,hmem,rfl⟩)) hl)
  obtain ⟨h₁,r,hr,h₂⟩ := h.near v hv hn
  constructor
  · have ha := offer_osc hf hF hy hv (h.sub hr) h₂
    have hb := hq.2 ⟨r,hr,rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [ha,hb,he']
  intro _ z hz
  have ha := offer_osc hf hF hy hv h.center h₁
  have hb := (hp.2 ⟨z,hz,rfl⟩).trans_eq he'.symm
  have hi := (abs_le.mp (hg z hz)).1
  have hj := (abs_le.mp (hg x h.center)).2
  simp only [offer] at ha hb ⊢
  linarith only [ha,hb,hi,hj,hδ]

variable {w₀ : Sample}

def Stable (θ : Params) (M d δ : ℝ) (w : Sample) :=
  Regular M d δ w.2.1 ∧
    Modulus.Endpoints 0 θ.t.val θ.t.property M (20*d) δ w.2.2.2 ∧
    Modulus.Endpoints 0 θ.s.val θ.s.property M (20*d) δ w.2.2.1 ∧
    (∀ j, |θ.x j| ≤ M) ∧ ∀ i, |θ.z i+w.1| ≤ M

theorem Stable.future (h : Stable θ M d δ w₀) (hs : Cut M d x S) (hδ : 0 ≤ δ)
    (j : Fin θ.n) :
    |future θ (Icc (-M) M) w₀ j - future θ S w₀ j| ≤ 2*δ ∧
      (future θ (Icc (-M) M) w₀ j ≠ future θ S w₀ j →
        Competitive M (10*δ) x θ.t (θ.x j) (w₀.2.1.1,w₀.2.2.2)) :=
  hs.change hδ h.1.output h.1.tracks h.2.1 (h.2.2.2.1 j)

theorem Stable.past (h : Stable θ M d δ w₀) (hs : Cut M d x S) (hδ : 0 ≤ δ)
    (i : Fin θ.m) :
    |past θ (Icc (-M) M) w₀ i - past θ S w₀ i| ≤ 2*δ ∧
      (past θ (Icc (-M) M) w₀ i ≠ past θ S w₀ i →
        Competitive M (10*δ) x θ.s (θ.z i+w₀.1) (-w₀.2.1.1,w₀.2.2.1)) := by
  have ho : Osc (M+2) d δ (-w₀.2.1.1) := by
    intro a b ha hb hab
    rw [ContinuousMap.neg_apply,ContinuousMap.neg_apply,neg_sub_neg,abs_sub_comm]
    exact h.1.input _ _ ha hb hab
  have hg := hs.change hδ ho (g := -w₀.2.1.1) (fun v _ => by
    rw [sub_self,abs_zero];linarith) h.2.2.1 (h.2.2.2.2 i)
  simp only [Average.past,neg_sub_neg,ne_eq,neg_inj]
  rw [abs_sub_comm]
  exact hg

end Average

end
end KPZ.Jump
