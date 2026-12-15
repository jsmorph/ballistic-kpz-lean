module

public import KPZ.EnvelopeBoxes.Chain

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

open ClockPath Comparison.Endpoint
variable {r : ℝ≥0} {k T C K L M : ℝ} {B : Box} {z : Labels k D → ℤ}

private theorem all_fin {N : ℕ} {f : Fin N → Timeline → Prop}
    (h : ∀ i, Except process C (f i)) :
    Except process (N*C) (fun ξ => ∀ i, f i ξ) := by
  simpa using Drift.all_except (S := Finset.univ) (fun i _ => h i)

def multiplicity (k T D : ℝ) : ℝ :=
  let M : ℝ := timeCount k T
  let N : ℝ := siteCount k D
  2*M*N+3*M*M*N*N

theorem union (h : Refines k t r a) (hT : 2 ≤ T) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hu : multiplicity k T D ≤ u)
    (hz : ∀ x ∈ B, ∃ i, x ∈ cellBox t a k (z i))
    (hb : ∀ p : Index k T, ∀ j : Labels k D,
      Except process (2 * exp (-(2*u))) (fun ξ =>
        Travel T r (a/8) (s+tick r p) (cellBox t a k (z j)) (clocksAt ξ) ∧
        Budget T r (a/8) (s+tick r p) (cellBox t a k (z j)) (clocksAt ξ) L))
    (hm : ∀ p q : Index k T, ∀ j j' : Labels k D,
      Except process (3 * exp (-(2*u))) (fun ξ =>
        Bridge r t a s p q (z j) (z j') (clocksAt ξ) M)) :
    Except process (exp (-u)) (fun ξ => Budget T t a s B (clocksAt ξ) (L+M+L)) := by
  have h₁ := all_fin (fun p => all_fin (hb p))
  have h₂ := all_fin (fun p => all_fin (fun q => all_fin (fun j => all_fin (hm p q j))))
  refine (h₁.and h₂).eventually ?_ |>.mono ?_
  · filter_upwards [regular_history] with ξ hξ hh
    exact h.chain hT hL hM hz hξ hh.1 hh.2
  have hp : multiplicity k T D ≤ exp u := by linarith only [hu,add_one_le_exp u]
  refine le_trans (le_of_eq (by unfold multiplicity;ring : _ =
    multiplicity k T D * exp (-(2*u)))) ?_
  exact (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans_eq
    (by rw [← exp_add];congr 1; ring)

private theorem iterate (h : Refines k t r a) (hT : 2 ≤ T) (hD : 1 ≤ D)
    (hu : multiplicity k T D ≤ u) (hu' : 1 ≤ u) (hl : 1024*u ≤ r)
    (hK : 1 ≤ K) (hC : 16*K ≤ C)
    (hb : ∀ (s : ℝ), 0 ≤ s → ∀ B : Box, Short B (D*widthAt r (a/8)) →
      Except process (exp (-(2*u))) (fun ξ =>
        Budget T r (a/8) s B (clocksAt ξ) (C*(2*u)*(a/8))))
    (ht : ∀ (a s : ℝ), Admissible r a → 0 ≤ s →
      ∀ B : Box, Short B (D*widthAt r a) →
      Except process (exp (-(r:ℝ)/512)) (fun ξ => Travel T r a s B (clocksAt ξ)))
    (hm : ∀ {t r : ℝ≥0} {a s u : ℝ}, Admissible t a → 0 ≤ s → 0 < (r:ℝ) →
      256*u ≤ r → ∀ {k T : ℝ} (p q : Index k T) (x y : ℤ),
      Except process (3 * exp (-(2*u)))
        (fun ξ => Bridge r t a s p q x y (clocksAt ξ) (8*K*u*a)))
    (hs : 0 ≤ s) (hB : Short B (D*widthAt t a)) :
    Except process (exp (-u)) (fun ξ => Budget T t a s B (clocksAt ξ) (C*u*a)) := by
  obtain ⟨z,hz⟩ := h.cover hD hB
  have hu₀ := zero_lt_one.trans_le hu'
  have ha := h.coarse.pos
  have hK' := zero_lt_one.trans_le hK
  have hC' : 0 < C := by linarith
  have hl' : 256*u ≤ r := by linarith
  have hL : 0 ≤ C*(2*u)*(a/8) := by positivity
  have hM : 0 ≤ 8*K*u*a := by positivity
  refine (union h hT hL hM hu hz ?_
    (fun p q j j' => hm h.coarse hs h.fine.time hl' p q (z j) (z j'))).imp ?_
  swap
  · exact fun _ hξ i hi => (hξ i hi).trans
      (by linarith only [mul_le_mul_of_nonneg_right hC (mul_pos hu₀ ha).le])
  intro p j
  have he := h.cellBox_short hD (z j)
  have hs' : 0 ≤ s+tick r p := by positivity
  exact ((ht _ _ h.fine hs' _ he).and (hb _ hs' _ he)).mono (by
    rw [two_mul (exp _)]
    exact add_le_add (exp_monotone (by linarith)) le_rfl)

theorem budget (hT : 2 ≤ T) (hD : 1 ≤ D) :
    ∃ C U : ℝ, 1 ≤ C ∧ 1 ≤ U ∧ ∀ {t : ℝ≥0} {a s u : ℝ}, Admissible t a →
      0 ≤ s → U ≤ u → ∀ B : Box, Short B (D*widthAt t a) →
        Except process (exp (-u)) (fun ξ => Budget T t a s B (clocksAt ξ) (C*u*a)) := by
  obtain ⟨K,hK,hm⟩ := bridge
  obtain ⟨k,hk,hr⟩ := refinement
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((travel (show 0 ≤ D by linarith) (show 0 ≤ T by linarith)).and (eventually_ge_atTop 16))
  have hR' : 16 ≤ (R:ℝ) := by exact_mod_cast (hR R le_rfl).2
  let C := max (16*K) (2*speed*k*(R+1024))
  let U := max 1 (multiplicity k T D)
  have h₁ : 16*K ≤ C := le_max_left _ _
  have h₂ : 2*speed*k*(R+1024) ≤ C := le_max_right _ _
  have hk' : 0 < k := by linarith
  have hU : 1 ≤ U := le_max_left _ _
  have hC : 1 ≤ C := by linarith
  have hv := speed_pos
  suffices ∀ n : ℕ, ∀ {t : ℝ≥0} {a s u : ℝ}, (t:ℝ) ≤ n → Admissible t a →
      0 ≤ s → U ≤ u → ∀ B : Box, Short B (D*widthAt t a) →
        Except process (exp (-u)) (fun ξ => Budget T t a s B (clocksAt ξ) (C*u*a)) by
    exact ⟨C,U,hC,hU,fun {t} => this _ (Nat.le_ceil (t:ℝ))⟩
  intro n
  induction n with
  | zero =>
    intro t a s u hn ha
    rw [Nat.cast_zero] at hn
    exact (ha.time.not_ge hn).elim
  | succ n ih =>
    intro t a s u hn ha hs hu B hB
    have hu₁ := hU.trans hu
    have hu₀ := zero_lt_one.trans_le hu₁
    have hC₀ := zero_lt_one.trans_le hC
    rcases le_or_gt (speed*(2*t)) (C*u*a) with he|he
    · apply (Except.of_ae (μ := process) (P := fun ξ =>
        Budget T t a s B (clocksAt ξ) (C*u*a)) ?_).mono (exp_pos _).le
      exact Eventually.of_forall fun _ i hi => (capped_upper _ _).trans
        ((mul_le_mul_of_nonneg_left (tests_near hi (by exact_mod_cast ha.base)).1 hv.le).trans he)
    have h₃ : k*((R:ℝ)+1024)*u < t := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*speed by positivity)
      have hh := le_mul_of_one_le_right (mul_pos hC₀ hu₀).le ha.one
      linarith only [he,hh,mul_le_mul_of_nonneg_right h₂ hu₀.le]
    have h₄ : k*((R:ℝ)+1024) < t := lt_of_le_of_lt
      (le_mul_of_one_le_right (by positivity) hu₁) h₃
    obtain ⟨r,h⟩ := hr ha (by
      linarith only [h₄,mul_le_mul_of_nonneg_left hR' hk'.le,hk'])
    have hl : 1024*u ≤ r := by
      apply le_of_mul_le_mul_left _ hk'
      linarith only [h₃,h.ratio,mul_nonneg
        (mul_pos hk' hu₀).le R.coe_nonneg]
    have hR₀ : R ≤ r := NNReal.coe_le_coe.mp (le_of_mul_le_mul_left
      (by linarith only [h₄,h.ratio,hk'] : k*(R:ℝ) ≤ k*r) hk')
    have he' : (r:ℝ) ≤ n := by
      rw [Nat.cast_succ] at hn
      linarith only [hn,h.smaller]
    exact iterate h hT hD ((le_max_right _ _).trans hu) hu₁ hl hK h₁
      (fun s hs => ih he' h.fine (u := 2*u) hs (by linarith)) (hR _ hR₀).1 hm hs hB

end
end KPZ.EnvelopeBoxes
