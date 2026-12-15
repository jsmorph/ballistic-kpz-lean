module

public import KPZ.Response.ShellTail
public import KPZ.Response.AnnulusControl

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open KPZ.Response.Trials

namespace Shell

open Annulus Comparison.Endpoint

def lower : ℕ → ℕ
  | 0 => 0
  | j+1 => 2^j

def strip (S : Set ℝ) (j : ℕ) (right : Bool) : Zone where
  S := S
  u := if right then lower j else -((2^j:ℕ):ℝ)
  v := if right then ((2^j:ℕ):ℝ) else -(lower j:ℝ)
  c := 0
  n := 2^j

theorem strip_tiles (S : Set ℝ) (j : ℕ) (σ : Bool) :
    (strip S j σ).tiles ⊆ region j := by
  rintro ⟨m,z⟩ hm
  cases j with
  | zero =>
    rw [region_zero]
    cases σ <;> simp [strip,Zone.tiles,lower,band,Int.floor_neg] at hm ⊢ <;> omega
  | succ j =>
    rw [region_succ]
    cases σ <;> simp [strip,Zone.tiles,lower,band,Int.floor_neg,Int.ceil_neg,-Nat.cast_pow] at hm ⊢ <;> omega

variable {S : Set ℝ} {ε C p Z k : ℝ}

def single (S : Set ℝ) (ε C p Z : ℝ) (j l : ℕ) : Set Input :=
  {y | ∀ σ, (strip S j σ).Control ε C p (severity Z j l) y}

theorem single_local (j l : ℕ) : Depends (region j) (single S ε C p Z j l) := by
  intro y w h
  exact forall_congr' fun σ =>
    (Zone.depends _ _ _ _ _).mono (strip_tiles S j σ) h

def Laws (ε C p : ℝ) :=
  ∀ A : Zone, A.S.Countable → 1 ≤ A.n → A.v-A.u ≤ A.n →
    ∀ Y : ℝ, 1 ≤ Y → Except law (C*exp (-Y)) (A.Control ε C p Y)

theorem single_bound (hS : S.Countable) (hz : 1 ≤ Z) (h : Laws ε C p) (j l : ℕ) :
    law.real (single S ε C p Z j l)ᶜ ≤ 2*C*exp (-severity Z j l) := by
  have hs (σ : Bool) : law.real {y | ¬(strip S j σ).Control ε C p (severity Z j l) y}
      ≤ C*exp (-severity Z j l) := by
    refine h _ hS (one_le_pow₀ (by norm_num)) ?_ _ (severity_ge hz j l)
    cases σ <;> simp [strip]
  rw [mul_assoc,two_mul]
  refine measureReal_mono ?_ |>.trans ((measureReal_union_le _ _).trans
    (add_le_add (hs false) (hs true)))
  intro y hy
  exact or_iff_not_imp_left.mpr fun hn h' => hy (by
    intro σ
    cases σ
    · exact of_not_not hn
    · exact h')

def Controlled (S : Set ℝ) (ε C p Z : ℝ) (D l : ℕ) (y : Input) :=
  ∀ j < D, y ∈ single S ε C p Z j l

/-- All required assignments satisfy the comparison estimates on their
individual time shells.  The confidence parameter grows linearly in
the distance between dyadic levels. -/
theorem shell_controls (he : 0 < ε) (he' : ε ≤ 1) (hk : 0 < k) :
    ∃ C p Z : ℝ, 1 ≤ C ∧ 1 ≤ p ∧ 1 ≤ Z ∧
      ∀ {D M : ℕ} (g : Grid D M) (N : ℝ≥0) (S : Set ℝ), S.Countable →
      ∃ E : Fin D → Fin M → Set Points, Events g E ∧ Tail N g E k ∧
        ∀ i, ∀ q ∈ all E i,
          Controlled S ε C p Z D (g.level i) q.1.2 ∧
          Controlled S ε C p Z D (g.level i) q.2.2 := by
  obtain ⟨C,p,hC,hp,h⟩ := Zone.controls he he'
  obtain ⟨Z,hZ,hz⟩ := confidence hC hk
  refine ⟨C,p,Z,hC,hp,hZ,?_⟩
  intro D M g N S hS
  obtain ⟨E,hE,ht,hu⟩ := tests g N (single S ε C p Z) single_local
    (single_bound hS hZ h) hz
  exact ⟨E,hE,ht,fun i q hq =>
    ⟨fun j hj => (hu ⟨j,hj⟩ i q (hq _)).1,fun j hj => (hu ⟨j,hj⟩ i q (hq _)).2⟩⟩

end Shell

end Coordinates

end Response

end
end KPZ
