module

public import KPZ.Sharp.Choice.Expectation

@[expose] public section

namespace KPZ.Sharp.Choice

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower Output ProbabilityTheory

variable {g : Grid} {c : Setup} {b C A B J δ ζ : ℝ} {p : Primary g c b C}
  {ω η : Inputs} {i j : ℤ}

def center {g : Grid} (u : Fin g.rows) := u.val*g.σ-g.s/2

def Available (g : Grid) (C D : ℝ) :=
  ∀ δ > (0:ℝ), ∃ J ≥ (0:ℝ), ∃ M > (0:ℝ), ∀ c, FrameAt g c →
    ∀ u : Fin g.rows, ∃ p : Primary g c (center u) C, ∀ A B, M ≤ A → 0 ≤ B →
      mean g c A B ≤ 1 → Nonempty (Plan p A B J δ
        ((∫ ω, edge g c 0 u A B ω ∂inputs c.Λ)+D*g.s))

def tolerance : ℝ := 1/2400000

theorem tol_pos : 0 < tolerance := by norm_num [tolerance]

theorem tol_le : tolerance ≤ 1 := by norm_num [tolerance]

theorem arbitrarily_small (x : ℝ) : ∃ t > (0:ℝ), t*x ≤ tolerance := by
  have ht : 0 < |x|+1 := by positivity
  refine ⟨tolerance/(|x|+1),div_pos tol_pos ht,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ ht]
  exact mul_le_mul_of_nonneg_left ((le_abs_self x).trans (by linarith)) tol_pos.le

theorem impossible {R D η I : ℝ} (hs : NoSaving c batch)
    (l : Plan p A (R*A) J δ (I+D*g.s))
    (he : I ≤ tolerance) (hd : D*g.s ≤ tolerance)
    (hδ : δ*(replacements.card*C) ≤ tolerance)
    (hη : η*(neighbors.card*R+previous.card*C+J) ≤ tolerance)
    (hr : 1 ≤ R) (ha : 1 ≤ A) (hj : 0 ≤ J) (hp : A*p.prob A ≤ η) : False := by
  have hr' := zero_le_one.trans hr
  have hh := l.obstruction hs (mul_nonneg hr' (zero_le_one.trans ha))
  have hp' := (le_mul_of_one_le_left (p.prob_nonneg _) ha).trans hp
  have h₁ := mul_le_mul_of_nonneg_right hp (mul_nonneg (Nat.cast_nonneg neighbors.card) hr')
  have h₂ := mul_le_mul_of_nonneg_right hp' (mul_nonneg (Nat.cast_nonneg previous.card) p.C_nonneg)
  have h₃ := mul_le_mul_of_nonneg_right hp' hj
  have h₄ : (1:ℝ)/3 ≤ (batch:ℝ)*(4*tolerance) := by
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    linarith only [he,hd,hδ,hη,h₁,h₂,h₃]
  norm_num [batch,tolerance] at h₄

theorem improves {D : ℝ} (h : Available g C D) (hd : D*g.s ≤ tolerance) :
    Improves g := by
  by_contra hh
  obtain ⟨L,hl⟩ := rigid_exists hh (D := batch) (by decide)
  obtain ⟨δ,hδ,hδ'⟩ := arbitrarily_small (replacements.card*C)
  obtain ⟨J,hj,M,hm,hM⟩ := h δ hδ
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨R,hr,hk⟩ := hl.menu tol_pos (show (U : Filter ℕ) ≤ atTop from Ultrafilter.of_le _)
  obtain ⟨η,hη,hη'⟩ := arbitrarily_small (neighbors.card*R+previous.card*C+J)
  obtain ⟨n,hn⟩ := (hk C (max M 1) (hm.trans_le (le_max_left _ _)) η hη).exists
  choose P hP using hM (L n) (hl.frame n)
  obtain ⟨A,ha,he,hp⟩ := hn (fun u => (P u).Y) (fun u => (P u).small)
  obtain ⟨u,hu⟩ := choose_phase _ _ _ _ he
  obtain ⟨l⟩ := hP u A (R*A) ((le_max_left _ _).trans ha)
    (mul_nonneg (zero_le_one.trans hr) (hm.le.trans ((le_max_left _ _).trans ha)))
    (he.trans tol_le)
  exact impossible (hl.price n) l hu hd hδ' hη' hr ((le_max_right _ _).trans ha) hj (hp u)

end
end KPZ.Sharp.Choice
