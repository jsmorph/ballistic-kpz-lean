module

public import KPZ.Road.Pair
public import KPZ.Road.Place

@[expose] public section

namespace KPZ.Road

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty

namespace Rule

variable {f : Frame} (r : Rule f)

/-- The lower pair of sides. -/
def valley : Route :=
  (r.flip.atPoint 0).high (r.atPoint (0,-400*f.drift))

/-- The upper pair of sides, joined to the lower path outside their crossings. -/
def ridge : Route :=
  ((r.atPoint 0).low (r.flip.atPoint (0,400*f.drift))).high r.valley

theorem valley_budget {Λ : ℕ} (hΛ : 0 < Λ) (j : ℤ) (k : ℕ) :
    r.valley.budget Λ j (k*f.layers) ≤ 2*k*r.mean Λ := by
  unfold valley
  apply (Route.high_budget _ _ hΛ _ _).trans
  rw [r.atPoint_budget _ hΛ,show (r.flip.atPoint 0).budget Λ j (k*f.layers) = k*r.flip.mean Λ
    from r.flip.atPoint_budget _ hΛ _ _,r.mean_flip]
  exact le_of_eq (by ring)

theorem ridge_budget {Λ : ℕ} (hΛ : 0 < Λ) (j : ℤ) (k : ℕ) :
    r.ridge.budget Λ j (k*f.layers) ≤ 4*k*r.mean Λ := by
  unfold ridge
  apply (Route.high_budget _ _ hΛ _ _).trans
  apply (add_le_add (Route.low_budget _ _ hΛ _ _) (r.valley_budget hΛ _ _)).trans
  rw [r.atPoint_budget _ hΛ,
    show (r.flip.atPoint (0,400*f.drift)).budget Λ j (k*f.layers) = k*r.flip.mean Λ
      from r.flip.atPoint_budget _ hΛ _ _,r.mean_flip]
  exact le_of_eq (by ring)

end Rule

structure Scale (f : Frame) (n m : ℕ) : Prop where
  drift : 0 < f.drift
  radius : f.radius ≤ f.drift
  speed : 0 ≤ f.slope
  winds : f.slope*f.layers = f.drift
  space : f.space ≤ 2*f.drift
  time : f.time ≤ f.layers
  duration : m ≤ f.layers
  steps : f.drift.natAbs ≤ n

variable {f : Frame} {n m : ℕ} {p : Point}

def stripBits (f : Frame) (m : ℕ) : Finset Point :=
  Finset.Ico (100*(f.layers:ℤ)) (100*f.layers+m) ×ˢ KPZ.window (100*f.drift) (2*f.drift.natAbs)

theorem strip_time (hp : p ∈ stripBits f m) : 100*(f.layers:ℤ) ≤ p.1 ∧ p.1 < 100*f.layers+m :=
  Finset.mem_Ico.mp (Finset.mem_product.mp hp).1

namespace Scale

variable (h : Scale f n m)
include h

theorem drift_real : (0:ℝ) < f.drift := by exact_mod_cast h.drift

theorem strip_space (hp : p ∈ stripBits f m) : 98*(f.drift:ℝ) ≤ p.2 := by
  have hx := mem_window.mp (Finset.mem_product.mp hp).2
  have := h.drift
  exact_mod_cast (show 98*f.drift ≤ p.2 by omega)

theorem strip_card (hn : 0 < n) : (stripBits f m).card ≤ 10*n*m := by
  rw [stripBits,Finset.card_product,Int.card_Ico,window_card]
  have he : ((100*(f.layers:ℤ)+m-100*f.layers).toNat) = m := by omega
  rw [he,mul_comm]
  exact Nat.mul_le_mul_right _ (by have := h.steps; omega)

theorem central {i : ℤ} (hi : 100*(f.layers:ℤ) ≤ i) (hi' : i ≤ 100*f.layers+m) :
    100*(f.drift:ℝ) ≤ f.slope*i ∧ f.slope*i ≤ 101*(f.drift:ℝ) := by
  have h₁ : 100*(f.layers:ℝ) ≤ i := by exact_mod_cast hi
  have h₂ : (i:ℝ) ≤ 101*f.layers := by
    exact_mod_cast (show i ≤ 101*(f.layers:ℤ) by have := h.duration; omega)
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ h.speed,
    mul_le_mul_of_nonneg_left h₂ h.speed,h.winds]

theorem first (r : Rule f) (ω : Inputs) :
    r.ridge.site ω (-(f.layers:ℤ)) = r.valley.site ω (-(f.layers:ℤ)) := by
  let j := -(f.layers:ℤ)
  have hx : (r.atPoint 0).site ω j ≤ (r.flip.atPoint 0).site ω j := by
    have h₁ := (abs_le.mp (r.atPoint_tracks 0 ω j)).2
    have h₂ := (abs_le.mp (r.flip.atPoint_tracks 0 ω j)).1
    simp only [Frame.line,Frame.flip,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,
      sub_zero,add_zero,j,Int.cast_neg,Int.cast_natCast] at h₁ h₂
    apply (Int.cast_le (R := ℝ)).mp
    linarith! only [h₁,h₂,h.winds,h.radius]
  exact max_eq_right ((min_le_left _ _).trans (hx.trans (le_max_left _ _)))

theorem last (r : Rule f) (ω : Inputs) :
    r.ridge.site ω (-(f.layers:ℤ)+↑(402*f.layers)) =
      r.valley.site ω (-(f.layers:ℤ)+↑(402*f.layers)) := by
  let j := -(f.layers:ℤ)+↑(402*f.layers)
  have hj : (j:ℝ) = 401*f.layers := by unfold j; push_cast; ring
  have hx : (r.flip.atPoint (0,400*f.drift)).site ω j ≤ (r.atPoint (0,-400*f.drift)).site ω j := by
    have h₁ := (abs_le.mp (r.flip.atPoint_tracks (0,400*f.drift) ω j)).2
    have h₂ := (abs_le.mp (r.atPoint_tracks (0,-400*f.drift) ω j)).1
    simp only [Frame.line,Frame.flip,hj,Int.cast_zero,sub_zero,Int.cast_mul,Int.cast_neg,
      Int.cast_ofNat] at h₁ h₂
    apply (Int.cast_le (R := ℝ)).mp
    linarith! only [h₁,h₂,h.winds,h.radius]
  exact max_eq_right ((min_le_right _ _).trans (hx.trans (le_max_right _ _)))

end Scale

end
end KPZ.Road
