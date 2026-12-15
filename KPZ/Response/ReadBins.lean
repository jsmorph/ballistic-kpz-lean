module

public import KPZ.Response.FineClocks

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

open scoped Classical

def project (s t x : ℝ) : ℝ := max s (min t x)

theorem project_mono (s t : ℝ) : Monotone (project s t) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem project_eq {s t a : ℝ} (hs : s ≤ a) (ht : a ≤ t) : project s t a = a := by
  rw [project,min_eq_right ht,max_eq_right hs]

theorem project_left {s t a : ℝ} (h : a ≤ s) : project s t a = s :=
  max_eq_left ((min_le_right _ _).trans h)

theorem project_right {s t a : ℝ} (hs : s ≤ t) (h : t ≤ a) : project s t a = t := by
  rw [project,min_eq_left h,max_eq_right hs]

private theorem clipped_bin {s t a b δ : ℝ} (hs : s ≤ t) (ha : a ≤ b) (he : b = a+δ)
    (h : ¬ (s ≤ a ∧ b ≤ t)) (B : Box) :
    ∀ᵐ ξ ∂process, ξ (s-δ,s+δ) B = [] → ξ (t-δ,t+δ) B = [] →
      ξ (project s t a,project s t b) B = [] := by
  by_cases h₁ : b ≤ s
  · rw [project_left (ha.trans h₁),project_left h₁]
    filter_upwards [inactive (le_refl s)] with ξ hξ _ _
    rw [hξ]
    rfl
  by_cases h₂ : t ≤ a
  · rw [project_right hs h₂,project_right hs (h₂.trans ha)]
    filter_upwards [inactive (le_refl t)] with ξ hξ _ _
    rw [hξ]
    rfl
  have hm := project_mono s t ha
  by_cases h₃ : a ≤ s
  · rw [project_left h₃] at hm ⊢
    have hb : project s t b ≤ b := max_le (not_le.mp h₁).le (min_le_right _ _)
    filter_upwards [subinterval (by linarith : s-δ ≤ s) hm
      (show project s t b ≤ s+δ by linarith) B] with ξ hξ h₄ _
    exact hξ h₄
  have h₄ := (not_le.mp h₃).le
  have h₅ : t ≤ b := (not_le.mp fun hh => h ⟨h₄,hh⟩).le
  rw [project_eq h₄ (not_le.mp h₂).le,project_right hs h₅] at hm ⊢
  filter_upwards [subinterval (by linarith : t-δ ≤ a) hm (show t ≤ t+δ by linarith) B]
    with ξ hξ _ h₆
  exact hξ h₆

def atom (B : Box) (u : B → ℕ) : History :=
  if h : ∃ i, u i ≠ 0 then [(h.choose:ℤ)] else []

theorem atom_eq {B : Box} {ω : Slice} (h : Consistent ω) (hl : (ω B).length ≤ 1) :
    atom B (fun i => (ω {i.val}).length) = ω B := by
  have hx (i : B) : ω {i.val} = restrict {i.val} (ω B) :=
    (h _ _ (Finset.singleton_subset_iff.mpr i.property)).symm
  have hh := h B B le_rfl
  cases he : ω B with
  | nil =>
    simp [atom,hx,he,restrict]
  | cons a l =>
    rw [he,List.length_cons] at hl
    have hu := List.length_eq_zero_iff.mp (show l.length = 0 by omega)
    subst l
    rw [he] at hh
    have ha : a ∈ B := by
      by_contra hn
      simp [restrict,hn] at hh
    have hp : ∃ i : B, (ω {i.val}).length ≠ 0 :=
      ⟨⟨a,ha⟩,by rw [hx ⟨a,ha⟩,he]; simp [restrict]⟩
    rw [atom,dite_eq_left hp]
    have hs (i : B) (hi : (ω {i.val}).length ≠ 0) : i.val = a := by
      rw [hx,he] at hi
      simp [restrict] at hi
      exact hi.symm
    exact congrArg (fun b => [b]) (hs _ hp.choose_spec)

def piece (y : Input) (s t : ℝ) (m : ℤ) (B : Box) (n : ℕ) (j : Fin (2^n)) : History :=
  if s ≤ date m n j ∧ date m n (j.val+1) ≤ t
  then atom B (fun i => y (m,i.val) n j)
  else []

theorem exact_pieces (s t : ℝ) (hs : s ≤ t) (m : ℤ) (B : Box) :
    ∀ᵐ ξ ∂process, ∀ᶠ n in atTop, ∀ j, piece (observe ξ) s t m B n j =
      ξ (project s t (date m n j),project s t (date m n (j.val+1))) B := by
  have hh (n : ℕ) (j : Fin (2^n)) : ∀ᵐ ξ ∂process,
      (ξ (bin m n j) B).length ≤ 1 → ξ (s-step n,s+step n) B = [] →
      ξ (t-step n,t+step n) B = [] → piece (observe ξ) s t m B n j =
        ξ (project s t (date m n j),project s t (date m n (j.val+1))) B := by
    have ha : date m n j ≤ date m n (j.val+1) := (bins_positive n (m,j)).le
    by_cases h : s ≤ date m n j ∧ date m n (j.val+1) ≤ t
    · filter_upwards [(bin_law n (m,j)).quasiMeasurePreserving.ae (clocks_consistent _)]
        with ξ hc hl _ _
      rw [piece,ite_eq_left h,project_eq h.1 (ha.trans h.2),project_eq (h.1.trans ha) h.2]
      exact atom_eq hc hl
    filter_upwards [clipped_bin hs ha (date_step m n j) h B] with ξ hξ _ h₁ h₂
    rw [piece,ite_eq_right h,hξ h₁ h₂]
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hh n)),fine m B,quiet s B,quiet t B]
    with ξ h h₁ h₂ h₃
  filter_upwards [h₁,h₂,h₃] with n h₁ h₂ h₃ j
  exact h n j (h₁ j) h₂ h₃

end Coordinates

end Response

end
end KPZ
