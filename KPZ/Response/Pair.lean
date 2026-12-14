module

public import KPZ.Response.Cut

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open ProbabilityTheory
open scoped ENNReal

def secondGain (t : ℝ≥0) : SamplePair → ℝ :=
  output (anchor (output walk t)) t 0

def secondLocal (t : ℝ≥0) (K : ℕ) (a b : ℝ) : SamplePair → ℝ :=
  localGain (t+t) K b 0 ∘ combine - localGain t K a 0 ∘ Prod.fst

def pairGap (R : ℕ) : SamplePair → ℝ := sampleGap R ∘ Prod.fst

def afterGap (t : ℝ≥0) (R : ℕ) : SamplePair → ℝ :=
  endpointGap (anchor (output walk t)) R ∘ Prod.fst

def localChange (t : ℝ≥0) (R K : ℕ) (a : ℝ) : SamplePair → ℝ :=
  endpointGap (localGain t K a) R ∘ Prod.fst

theorem pairGap_norm (V t : ℝ≥0) (R : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    NormBound (doubleLaw V t) (pairGap R) p (normalNorm V p * √(2*R : ℝ)) :=
  (sampleGap_norm V t R hp).comp measurePreserving_fst

theorem afterGap_eq (t : ℝ≥0) (R : ℕ) :
    afterGap t R = pairGap R + (endpointGap (gain walk t) R ∘ Prod.fst) := by
  funext p
  simp only [afterGap,pairGap,sampleGap,endpointGap,anchor,gain,Function.comp_apply,
    Pi.sub_apply,Pi.add_apply]
  ring

theorem secondGain_split (V t : ℝ≥0) :
    gain walk (t+t) 0 ∘ combine =ᵐ[doubleLaw V t] gain walk t 0 ∘ Prod.fst + secondGain t := by
  have h : MeasurePreserving (fun p : SamplePair => (p.1.2,p.2)) (doubleLaw V t)
      ((clocks t).prod (clocks t)) :=
    measurePreserving_snd.comp (measurePreserving_prodAssoc _ _ _)
  filter_upwards [h.quasiMeasurePreserving.ae (Equilibrium.regular_pair t t)] with p hp
  exact gain_split walk p.1.1 hp.1 hp.2.1 hp.2.2 t t

theorem secondGain_eq (V t : ℝ≥0) :
    secondGain t =ᵐ[doubleLaw V t] gain walk (t+t) 0 ∘ combine - gain walk t 0 ∘ Prod.fst := by
  filter_upwards [secondGain_split V t] with p hp
  rw [Pi.sub_apply,hp,Pi.add_apply,add_sub_cancel_left]

variable {V t : ℝ≥0} {K M R : ℕ} {a b : ℝ}

/-- The middle variables use the increments on `(-M,M]` and both clock histories
in `[-M,M]`.  The outer pair uses the remaining increments and endpoint clocks. -/
theorem ends_independent (V t : ℝ≥0) (a b : ℝ) (hK : K ≤ M) (hR : M+K < R) :
    IndepFun (fun p => (secondLocal t K a b p,pairGap M p))
      (fun p => ((pairGap R - pairGap M) p,localChange t R K a p)) (doubleLaw V t) := by
  let F := edges 0 (R+K) \ edges 0 M
  let D := window R K ∪ window (-R) K
  have he : Disjoint (edges 0 M) F := Finset.disjoint_sdiff
  have hc : Disjoint (window 0 M) D := by
    apply Finset.disjoint_left.mpr
    intro j hj
    simp only [D,Finset.mem_union,mem_window] at hj ⊢
    omega
  have h₁ : window 0 K ⊆ window 0 M := fun _ hj =>
    mem_window.mpr ((mem_window.mp hj).trans hK)
  have h₂ : edges R K ⊆ F := by
    intro j hj
    simp only [F,Finset.mem_sdiff,mem_edges] at hj ⊢
    omega
  have h₃ : edges (-R) K ⊆ F := by
    intro j hj
    simp only [F,Finset.mem_sdiff,mem_edges] at hj ⊢
    omega
  have h₄ : edges 0 R \ edges 0 M ⊆ F :=
    Finset.sdiff_subset_sdiff (edges_mono (by omega) _) (Finset.Subset.refl _)
  have hL := (localGain_determined V (t+t) b (edges_mono hK 0) h₁).combine
  have hS := (localGain_determined V t a (edges_mono hK 0) h₁).first
  have hI := (endpointGap_determined V t (Finset.Subset.refl (edges 0 M)) (window 0 M)).first
  have hO := (outerGap_determined V t (by omega : M ≤ R) h₄ D).first
  have hZ : Determined (sampleLaw V t) (data F D) (endpointGap (localGain t K a) R) :=
    (localGain_determined V t a h₂ Finset.subset_union_left).sub
      (localGain_determined V t a h₃ Finset.subset_union_right)
  exact ((hL.sub hS).pair hI).independent (hO.pair hZ.first) (bothData_independent V t he hc)

theorem localChange_mean
    (h : ∀ i, Integrable (localGain t K a i) (sampleLaw V t)) (R : ℕ) :
    (∫ p, localChange t R K a p ∂doubleLaw V t) = 0 := by
  simp only [localChange,Function.comp_apply,doubleLaw,integral_fun_fst,probReal_univ,one_smul]
  rw [endpointGap,integral_sub' (h _) (h _),localGain_mean,localGain_mean V t K a (-R),sub_self]

end Response

end
end KPZ
