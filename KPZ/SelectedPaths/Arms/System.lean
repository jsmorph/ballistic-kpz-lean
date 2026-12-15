module

public import KPZ.SelectedPaths.Arms.Windows

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}
  {d e : Wall g} {p : List Vertex}
  {a b : End g}
  {H L h₀ : ℕ} {x : Point}

theorem phases_pos (g : Grid) : 0 < (Fintype.card (Phases g):ℝ) := by
  have := g.rows_pos
  simp only [Phases,Fintype.card_prod,Fintype.card_fin]
  positivity

def phaseAt (P : Phases g) (i : ℤ) := if i % 2 = 0 then P.1 else P.2

def pairAt (g : Grid) (i : ℤ) : Phases g ≃ Phases g :=
  if i % 2 = 0 then Equiv.refl _ else Equiv.prodComm _ _

theorem pairAt_eq (p : Phases g) (i : ℤ) : pairAt g i p = (phaseAt p i, phaseAt p (i+1)) := by
  by_cases hi : i%2 = 0
  · rw [pairAt,phaseAt,phaseAt,ite_eq_left hi,ite_eq_left hi,
      ite_eq_right (show (i+1)%2 ≠ 0 by omega)]
    rfl
  rw [pairAt,phaseAt,phaseAt,ite_eq_right hi,ite_eq_right hi,
    ite_eq_left (show (i+1)%2 = 0 by omega)]
  rfl

open Classical in
def panelWall (J h : ℕ) (p : Phases g) (i k : ℤ) :=
  if marker g J h i k then original g i k else draw (phaseAt p i) i

def step (c : Setup) (J h : ℕ) (p : Phases g) (i k : ℤ) (A B : ℝ) :=
  toll c i k (panelWall J h p i k) (panelWall J h p (i+1) k) A B

def average (g : Grid) (c : Setup) (J h : ℕ) (i k : ℤ) (A B : ℝ) (ω : Inputs) :=
  (∑ p : Phases g, step c J h p i k A B ω) / Fintype.card (Phases g)

def mixedMean (g : Grid) (c : Setup) (A B : ℝ) :=
  (∑ p : Phases g, ∫ ξ, pairValue c p A B ξ ∂privateLaw c.Λ) / Fintype.card (Phases g)

def clipMean (g : Grid) (c : Setup) (A : ℝ) :=
  (∑ p : Phases g, ∫ ξ, max (-A) (min (X c p ξ) A) ∂privateLaw c.Λ) / Fintype.card (Phases g)

theorem symmetric_mean (hg : FrameAt g c) (hp : Passable g c) (ha : 0 ≤ A) :
    clipMean g c A = mixedMean g c A A := by
  simp only [clipMean,mixedMean,pair_eq hg hp _ ha ha]

theorem mixedMean_eq (hg : FrameAt g c) (A B : ℝ) :
    mixedMean g c A B = (∑ p : Phases g, ∫ ω, toll c 0 0 (draw p.1 0) (draw p.2 (0+1))
      A B ω ∂inputs c.Λ) / Fintype.card (Phases g) := by
  rw [mixedMean]
  apply congrArg (· / (Fintype.card (Phases g):ℝ))
  exact Finset.sum_congr rfl fun p _ => (toll_pair hg p 0 0 _ _).symm

theorem average_measurable (g : Grid) (c : Setup) (J h : ℕ) (i k : ℤ) (A B : ℝ) :
    Measurable (average g c J h i k A B) :=
  (Finset.measurable_fun_sum _ (fun _ _ => toll_measurable _ _ _ _ _ _ _)).div_const _

theorem average_abs (ha : 0 ≤ A) (hb : 0 ≤ B) (g : Grid) (c : Setup) (J h : ℕ)
    (i k : ℤ) (ω : Inputs) : |average g c J h i k A B ω| ≤ A+B := by
  rw [average,abs_div,abs_of_pos (phases_pos g),div_le_iff₀ (phases_pos g)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g := fun _ => A+B) (fun _ _ => toll_abs ha hb _ _ _ _ _ _)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

theorem average_uses (hg : FrameAt g c) (J h : ℕ) (i k : ℤ) (A B : ℝ) :
    Uses (neighborhood g c i k) (average g c J h i k A B) := by
  intro ω η he
  exact congrArg (· / (Fintype.card (Phases g):ℝ)) (Finset.sum_congr rfl
    fun _ _ => toll_uses hg _ _ _ _ _ _ ω η he)

theorem average_integral (ha : 0 ≤ A) (hb : 0 ≤ B) (g : Grid) (c : Setup) (J h : ℕ) (i k : ℤ) :
    ∫ ω, average g c J h i k A B ω ∂inputs c.Λ =
      (∑ p : Phases g, ∫ ω, step c J h p i k A B ω ∂inputs c.Λ) / Fintype.card (Phases g) := by
  unfold average step
  rw [integral_div,integral_finsetSum _ (fun _ _ => toll_integrable ha hb _ _ _ _ _)]

theorem average_bulk (hg : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : ¬ boundary g J h₀ i k) :
    ∫ ω, average g c J h₀ i k A B ω ∂inputs c.Λ = mixedMean g c A B := by
  have he (p : Phases g) : ∫ ω, step c J h₀ p i k A B ω ∂inputs c.Λ =
      ∫ ξ, pairValue c (pairAt g i p) A B ξ ∂privateLaw c.Λ := by
    rw [step,panelWall,panelWall,ite_eq_right (not_or.mp hl).1,
      ite_eq_right (not_or.mp hl).2,← toll_pair hg _ i k,pairAt_eq]
  rw [average_integral ha hb,mixedMean]
  simp_rw [he]
  exact congrArg (· / (Fintype.card (Phases g):ℝ)) (Equiv.sum_comp (pairAt g i)
    fun p => ∫ ξ, pairValue c p A B ξ ∂privateLaw c.Λ)

theorem average_boundary (hg : FrameAt g c) (ha : 0 ≤ A) (hb : 0 ≤ B) (J h : ℕ) (i k : ℤ) :
    -208000000 ≤ ∫ ω, average g c J h i k A B ω ∂inputs c.Λ := by
  rw [average_integral ha hb,le_div_iff₀' (phases_pos g)]
  apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) (fun p _ =>
    mean_lower hg i k (panelWall J h p i k) (panelWall J h p (i+1) k) ha hb))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end
end KPZ.SelectedPaths.Arms
