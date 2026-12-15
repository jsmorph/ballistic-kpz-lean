module

public import KPZ.Sharp.Second

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels

def Controlled (g : Grid) (ε : ℝ) (c : Setup) (m : ℕ) :=
  OnEvents (inputs c.Λ) (fun N ω => ∀ X, Eligible c 0 1 N ω X →
    totalExcess c X g.speed N m ≤ ε*N)

structure Selected (g : Grid) (D : ℕ) (ε : ℝ) (d : Setup) : Prop where
  chosen : ∃ c m, Second g D m c d ∧ 2 ≤ m ∧ 1 ≤ ε*m ∧
    |pace c*g.speed| < (c.Λ:ℝ)^10 ∧ penalty c g.speed*m ≤ ε ∧ Controlled g ε c m

variable {g : Grid} {D : ℕ} {ε : ℝ}

theorem selected_exists (h : ¬ Improves g) (hD : 2 ≤ D) (hε : 0 < ε) :
    ∃ d, Selected g D ε d := by
  obtain ⟨b,hb⟩ := unbounded_failure h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let F : Filter ℕ := U
  have hK := hb.mono_left (show F ≤ atTop from Ultrafilter.of_le _)
  have hs : Spacing 400000 4800000 := ⟨by decide,by decide⟩
  have he : ∀ᶠ m : ℕ in atTop, ∀ᶠ i in F, Controlled g ε (b i).old m :=
    excess_events (U := U) hs g.speed_pos.le (speed_limit hK) (fun _ => 0) 1 hε
  obtain ⟨m,hm,h₁,h₂⟩ := ((eventually_ge_atTop 2).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/ε))).and
      (eventually_ge_atTop (eventually_atTop.mp he).choose))).exists
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (4*(m:ℝ)) (by norm_num : 1 < (2:ℝ))
  let T := D^j*m
  have hu : ∀ᶠ i in F, ∀ k ∈ Finset.Icc m T, Controlled g ε (b i).old k := by
    apply (eventually_all_finset _).mpr
    intro k hk
    exact (eventually_atTop.mp he).choose_spec k (h₂.trans (Finset.mem_Icc.mp hk).1)
  obtain ⟨i,h₃,h₄,h₅⟩ := (hu.and ((hK.eventually (eventually_ge_atTop (T:ℝ))).and
    (hK.eventually (eventually_ge_atTop (T/ε))))).exists
  obtain ⟨k,hk,hk',hh⟩ := (b i).drop hD hm h₄ hj
  have hk₀ : (k:ℝ) ≤ T := by exact_mod_cast hk'
  obtain ⟨d,hd⟩ := (b i).second hD (hm.trans hk) (hk₀.trans h₄) hh
  refine ⟨d,⟨(b i).old,k,hd,hm.trans hk,?_,(b i).interior,?_,
    h₃ _ (Finset.mem_Icc.mpr ⟨hk,hk'⟩)⟩⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hε).mp (h₁.trans (Nat.cast_le.mpr hk))
  apply (mul_le_mul_of_nonneg_right (b i).penalty_small (Nat.cast_nonneg k)).trans
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (b i).K_pos,mul_comm ε]
  exact hk₀.trans ((div_le_iff₀ hε).mp h₅)

end
end KPZ.Sharp
