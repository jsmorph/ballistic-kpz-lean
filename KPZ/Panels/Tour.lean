module

public import KPZ.Panels.Variation

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Junction Comparison Savings KPZ.Lattice

variable {c : Setup} {X : ℤ → ℤ} {N d L : ℕ} {x : Point} {p : Corner}
  {τ u v : ℝ} {S : Finset Point}

theorem swap_cover (h : Cover (coords true 0) τ p u v S) :
    Cover (coords false 0) τ p.swap v u S := by
  induction h with
  | empty _ ha hb => exact .empty _ hb ha
  | visit _ hx hc ha hb ih =>
    refine .visit ih hx ?_ hb ha
    simpa [coords,Savings.orient,travel,add_comm] using hc

theorem coords_embed : coords false 0 = embed := by
  ext x <;> simp [coords,Savings.orient,embed]

theorem cover_tour (h : Cover embed τ p u v S) (ht : 0 ≤ τ)
    (hl : travel (embed x) p + u+v+2*τ*S.card ≤ L) : Tour x L S := by
  induction h generalizing x L with
  | empty => exact .empty _ _
  | @visit p q a b u v S y h hy hc ha hb ih =>
    have h₁ : (step x y:ℝ) + travel (embed y) q + u+v+2*τ*S.card ≤ L := by
      rw [Finset.card_insert_of_notMem hy,Nat.cast_add,Nat.cast_one] at hl
      have he : travel p q + u+v ≤ a+b := by unfold travel; linarith only [ha,hb]
      rw [← travel_step]
      linarith only [he,hl,hc,travel_comm q (embed y),travel_triangle (embed x) p q,
        travel_triangle (embed x) q (embed y)]
    have h₂ : step x y ≤ L := by
      have h₀ := mul_nonneg (show 0 ≤ 2*τ by positivity) (Nat.cast_nonneg (α := ℝ) S.card)
      exact_mod_cast (show (step x y:ℝ) ≤ L by
        linarith only [h₁,h₀,h.nonneg.1,h.nonneg.2,travel_nonneg (embed y) q])
    refine .cons (ih (x := y) (L := L-step x y) ?_) hy (by omega)
    rw [Nat.cast_sub h₂]
    linarith only [h₁]

theorem path_cover (hb : (atRow c X 0).natAbs ≤ N) (d : ℕ) :
    Cover (coords false 0) (2*d+1) 0 N (17*variation c X N) (cells c X N d) := by
  have h₀ : |(atRow c X 0:ℝ)| ≤ N := by rw [← abs_cast]; exact_mod_cast hb
  have hv : (N:ℝ) ≤ variation c X N := by exact_mod_cast variation_ge c X N
  have hm : 0 ≤ movement c X N 1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf := full_cover c X N d (le_refl (0:ℝ)) (show 0 < 1 by decide)
    (show 1 ≤ 1 from le_rfl) (matching c X N 1)
  have hg : shearing 1 0 (matching c X N 1) = 0 := by ext x; simp [shearing]
  rw [hg,show width 0 1 d = 2*d+1 by unfold width; push_cast; ring] at hf
  exact swap_cover (p := 0) (cover_mono hf (by
    linarith only [unit_excess c X N,h₀,hv,hm,matching_bound c X N (show 0 < 1 by decide)]) le_rfl)

def tourFactor (d : ℕ) := 18+10*(2*d+1)^3

theorem tourFactor_pos (d : ℕ) : 0 < tourFactor d := by unfold tourFactor; omega

theorem path_tour (hb : (atRow c X 0).natAbs ≤ N) (hn : 0 < N) (d : ℕ) :
    Tour 0 (tourFactor d * variation c X N) (cells c X N d) := by
  have hh := path_cover hb d
  rw [coords_embed] at hh
  apply cover_tour hh (by positivity)
  rw [show travel (embed (0:Point)) 0 = 0 by simp [travel,embed],zero_add]
  have hv := variation_ge c X N
  have hx : (cells c X N d).card ≤ 5*variation c X N*(2*d+1)^2 :=
    (cells_size c X N d).trans (Nat.mul_le_mul_right _ (by omega))
  exact_mod_cast (show N+17*variation c X N+2*(2*d+1)*(cells c X N d).card ≤
      tourFactor d*variation c X N by
    calc
      _ ≤ variation c X N+17*variation c X N+
          2*(2*d+1)*(5*variation c X N*(2*d+1)^2) := by gcongr
      _ = _ := by unfold tourFactor; ring)

end
end KPZ.Panels
