module

public import KPZ.FreeWindow.Route

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

open Response HeightMoments

variable {P : ℝ → List Move} {l : List Move} {z H : ℝ}

open Comparison.Endpoint

variable {M J : ℕ} {δ C : ℝ}

theorem lower (hb : |b| < 1) (hK : 100 ≤ K) (hC : 0 < C) (hp : p < 1) :
    ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, (n : ℝ) ≤ C*s → p < chance b K s n := by
  filter_upwards [Short.subdivision hb hK hC hp] with s hs n hn
  obtain ⟨J,M,δ,hs',hm,hm',hl,hδ,hd,hk,hpart⟩ := hs n hn
  have h := reach hb hs' (inv_pos.mpr hC).le hδ hm hm' hpart le_rfl hl
  have he : Except process (J*δ) (fun ξ => Confined b K s n (clocksAt ξ)) :=
    h.imp fun _ hr => hr.confined hk
  let S := {ξ | Confined b K s n (clocksAt ξ)}
  have hx := measureReal_union_le (μ := process) S Sᶜ
  rw [union_compl_self,probReal_univ] at hx
  change process.real Sᶜ ≤ _ at he
  change p < process.real S
  linarith

theorem length_ratio {α : Type*} {l : Filter α} {s L : α → ℕ}
    (hb : |b| < 1) (hK : 100 ≤ K) (hp : p < 1) (hs : Tendsto s l atTop)
    (hL : ∀ᶠ i in l, First b K p (s i) (L i)) :
    Tendsto (fun i => (L i : ℝ) / s i) l atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  have hC : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [hL, hs.eventually (lower hb hK hC hp),
    hs.eventually (eventually_gt_atTop 0)] with i hi h hs'
  refine (le_div_iff₀ (by exact_mod_cast hs' : 0 < (s i : ℝ))).mpr (le_of_not_gt ?_)
  intro hx
  exact (h _ (hx.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))).not_ge
    hi.2.1

end
end KPZ.FreeWindow
