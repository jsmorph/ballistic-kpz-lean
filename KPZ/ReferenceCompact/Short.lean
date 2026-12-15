module

public import KPZ.ReferenceCompact.Cells
public import KPZ.Drift.ZoomEvents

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
variable {γ : ProbabilityMeasure Draw}
open Geodesics
open Profiles (Time)
open Drift (canonicalWidth canonicalWidth_pos)
variable {τ : Time} {f : Track} {g : ℝ → ℝ} {s₁ s₂ : ℝ}
open Drift (canonicalHeight canonicalHeight_pos canonicalWidth_sq canonicalHeight_cube QuadraticShape)
open Profiles (ShapeAt)
open Drift (squareCost squareCost_apply)
variable {e : ℕ → ℝ} {N₀ : ℕ}

def Small (K A : ℝ) (n : ℕ) (F : Passage) :=
  ∀ s t : ℝ, -K ≤ s → t ≤ K → Tick n s → Tick n t → Short K A n s t F

def Mesh (K : ℝ) (F : Passage) :=
  ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Summable e ∧ ∀ᶠ n in atTop, Small K (e n) n F

theorem Joint.cell (h : Joint κ Q γ) (hk : 0 ≤ K) (hc : 1 ≤ C) (hp : 1 ≤ p)
    (hq : ∀ τ : Time, Except (Q : Measure Passage) (C*exp (-(100*((n:ℝ)+1))))
      (ShapeAt canonicalHeight canonicalWidth squareCost (1/2) C p τ 0 (100*(n+1))))
    (ha : Tick n a) (hb : Tick n b) :
    Except (Q : Measure Passage) (C*exp (-(100*((n:ℝ)+1))))
      (Short K (cost K C p n) n a b) := by
  by_cases hh : a < b ∧ b-a ≤ 8*step n
  · apply ((hq ⟨b-a,sub_pos.mpr hh.1⟩).pull (h.translation 0 a)).imp
    exact fun _ => short_of_shape hk hc hp hh.1 (ha.separated hb hh.1) hh.2
  apply Comparison.Endpoint.Except.mono _ (by positivity : 0 ≤ C*exp (-(100*((n:ℝ)+1))))
  exact Comparison.Endpoint.Except.of_ae (Eventually.of_forall fun _ ht hu => (hh ⟨ht,hu⟩).elim)

theorem grid_cost (K n : ℕ) (hc : 1 ≤ C) :
    (((chunk K n) ×ˢ (chunk K n)).card:ℝ) * (C*exp (-(100*((n:ℝ)+1)))) ≤
      ((2*(K:ℝ)+1)^2*C) * (64*exp (-100))^n := by
  have he : exp (-(100*((n:ℝ)+1))) ≤ exp (-100)^n := by
    rw [← Real.exp_nat_mul]
    exact exp_le_exp.mpr (by linarith)
  rw [Finset.card_product,Nat.cast_mul]
  apply le_trans (b := ((2*K+1:ℝ)*8^n)*((2*K+1:ℝ)*8^n)*(C*exp (-100)^n))
  · gcongr <;> exact chunk_card K n
  rw [mul_pow,show (64:ℝ)^n = (8^n:ℝ)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
  exact le_of_eq (by ring)

theorem Joint.mesh (h : Joint κ Q γ) (K : ℕ) :
    ∀ᵐ F ∂(Q : Measure Passage), Mesh K F := by
  obtain ⟨C,p,hC,hp,hq⟩ := h.shape (1/2) (by norm_num)
  let E (n : ℕ) := {F : Passage | ¬ Small K (cost K C p n) n F}
  have he (n : ℕ) : (Q : Measure Passage) (E n) ≤
      ENNReal.ofReal (((2*(K:ℝ)+1)^2*C) * (64*exp (-100))^n) := by
    let P (ij : ℤ × ℤ) : Passage → Prop :=
      Short K (cost K C p n) n (ij.1*step n) (ij.2*step n)
    have hr : 1 ≤ 100*((n:ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    have ha (ij : ℤ × ℤ) (_ : ij ∈ (chunk K n) ×ˢ (chunk K n)) :
        Except (Q : Measure Passage) (C*exp (-(100*((n:ℝ)+1)))) (P ij) :=
      h.cell (by positivity) hC hp (fun τ => hq τ 0 _ hr) ⟨ij.1,rfl⟩ ⟨ij.2,rfl⟩
    have hs : Except (Q : Measure Passage) (((2*(K:ℝ)+1)^2*C) * (64*exp (-100))^n)
        (Small K (cost K C p n) n) := by
      apply ((Drift.all_except ha).mono (grid_cost K n hC)).imp
      intro F hF s t hs ht hs' ht' hst
      obtain ⟨i,hi,rfl⟩ := hs'.index hs (hst.le.trans ht)
      obtain ⟨j,hj,rfl⟩ := ht'.index (hs.trans hst.le) ht
      exact hF (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩) hst
    simpa only [Comparison.Endpoint.Except,Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal hs
  have ht : 64*exp (-100) < 1 := by
    rw [Real.exp_neg,mul_inv_lt_iff₀ (exp_pos _)]
    linarith only [Real.add_one_le_exp 100]
  have hu : ∑' n, (Q : Measure Passage) (E n) ≠ ∞ :=
    ne_top_of_le_ne_top ((summable_geometric_of_lt_one (by positivity) ht).mul_left
      ((2*(K:ℝ)+1)^2*C)).tsum_ofReal_ne_top (tsum_le_tsum he)
  filter_upwards [ae_eventually_notMem hu] with F hF
  refine ⟨_,cost_nonneg (Nat.cast_nonneg K) hC p,cost_summable _ _ _,?_⟩
  simpa only [E,mem_ofPred_eq,not_not] using hF

end
end KPZ.ReferenceCompact
