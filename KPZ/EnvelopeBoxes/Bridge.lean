module

public import KPZ.EnvelopeBoxes.Times
public import KPZ.EnvelopeBoxes.Travel

@[expose] public section

namespace KPZ.EnvelopeBoxes

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Barrier PressureBlocks BoxBounds Intervals
noncomputable section

variable {t : ℝ≥0} {m D u s a : ℝ} {x y : ℤ}

open ClockPath
variable {r : ℝ≥0} {k T L : ℝ} {n i : ℕ} {w : ℝ → Slice}

theorem coherent_rows (hw : Regular w) (s : ℝ) (n : ℕ) :
    Coherent (blocks w s n) := by
  intro i
  simp only [blocks,Barrier.RealTime.rows,BoxBounds.timeline,NNReal.coe_one,mul_one]
  apply BoxBounds.consistent hw
  gcongr
  omega

theorem append_rows (w : ℝ → Slice) (s : ℝ) (i n : ℕ) :
    blocks w s (i+n) = Fin.append (blocks w s i) (blocks w (s+i) n) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun m => ?_) j
  · rw [Fin.append_left]
    rfl
  simp [Fin.append_right,blocks,Barrier.RealTime.rows,BoxBounds.timeline,add_assoc]

theorem stitch (hw : Regular w) {z : ℤ} {M : ℝ}
    (h₁ : Passage (blocks w s i) {x} {y} L)
    (h₂ : Passage (blocks w (s+i) n) {y} {z} M) :
    Passage (blocks w s (i+n)) {x} {z} (L+M) := by
  rw [append_rows]
  exact append_passage (coherent_rows hw _ _) (coherent_rows hw _ _) h₁ h₂

def Central (t : ℝ≥0) (a : ℝ) (n : ℕ) (x y : ℤ) :=
  (n:ℝ) ≤ 2*t ∧ (x=y ∨ (t:ℝ) ≤ 5*n ∧ |(y:ℝ)-x| ≤ 13/100 * widthAt t a)

theorem Central.aim (h : Central t a n x y) (ha : Admissible t a) (hn : 0 < n) :
    Aimed n x y (4*a) ∧ |(y:ℝ)-x| ≤ 3/4*n := by
  have ht := ha.time
  have hp := ha.pos
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hβ : beta n ≤ 4*a := by
    rcases le_total t (n:ℝ≥0) with h₁|h₁
    · have h₂ := ha.beta (m := 2) h₁ (by simpa using h.1)
      linarith only [h₂]
    exact (beta_mono (by positivity) h₁).trans (by linarith only [ha.lower,hp])
  have h₁ : a/t ≤ (4*a)/(n:ℝ) := (div_le_div_iff₀ ht hn').mpr (by
    linarith only [mul_le_mul_of_nonneg_left h.1 hp.le,mul_pos hp ht])
  have h₂ := (div_pos hp ht).le
  have h₃ := width_mono h₂ (h₂.trans h₁) h₁
  have h₄ := (width_mem h₂).1
  rcases h.2 with rfl|⟨h₅,h₆⟩
  · have hw : 0 ≤ widthAt n (4*a) :=
      mul_nonneg hn'.le (width_mem (h₂.trans h₁)).1
    simp only [sub_self,abs_zero]
    exact ⟨⟨hβ,by simp;positivity⟩,by positivity⟩
  have hh : widthAt t a ≤ 5*widthAt n (4*a) := by
    unfold widthAt
    linarith only [mul_le_mul_of_nonneg_right h₅ h₄,mul_le_mul_of_nonneg_left h₃ hn'.le]
  exact ⟨⟨hβ,by linarith only [h₆,hh,ha.width_pos]⟩,
    by linarith only [h₅,h₆,hn',ha.width_le]⟩

def Bridge (r t : ℝ≥0) (a s : ℝ) (p q : Index k T) (x y : ℤ) (w : ℝ → Slice) (L : ℝ) :=
  let n := tick r q - tick r p
  (r:ℝ) ≤ 2*n → Central t a n x y →
    ∀ ε : ℝ, 0 < ε → Passage (blocks w (s+tick r p) n) {x} {y} (L+ε)

theorem bridge :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {t r : ℝ≥0} {a s u : ℝ}, Admissible t a → 0 ≤ s → 0 < (r:ℝ) →
    256*u ≤ r → ∀ {k T : ℝ} (p q : Index k T) (x y : ℤ),
    Comparison.Endpoint.Except process (3 * exp (-(2*u)))
      (fun ξ => Bridge r t a s p q x y (clocksAt ξ) (8*K*u*a)) := by
  obtain ⟨K,hK,h⟩ := point_tail
  refine ⟨K,hK,?_⟩
  intro t r a s u ha hs hr hu k T p q x y
  let n := tick r q - tick r p
  by_cases hc : (r:ℝ) ≤ 2*n ∧ Central t a n x y
  · have hn : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (by linarith only [hc.1,hr])
    obtain ⟨h₁,h₂⟩ := hc.2.aim ha hn
    have he : Comparison.Endpoint.Except (grid 1 n) (2*exp (-(2*u)))
        (fun ω => cost {x} {y} ω ≤ 8*K*u*a) := by
      simp only [Comparison.Endpoint.Except,not_le]
      rw [show 8*K*u*a=K*(2*u)*(4*a) by ring]
      exact h _ _ _ _ h₁ _
    refine (((he.and (viable hn h₂)).pull
      (blocks_law (by positivity : 0 ≤ s+tick r p) n)).imp ?_).mono ?_
    · exact fun _ hw _ _ _ hε => path_le hw.2 (hw.1.trans_lt (lt_add_of_pos_right _ hε))
    linarith only [show exp (-(n:ℝ)/64) ≤ exp (-(2*u)) from
      exp_monotone (by linarith only [hc.1,hu])]
  exact (Comparison.Endpoint.Except.of_ae (μ := process)
    (Eventually.of_forall fun ξ => (show Bridge r t a s p q x y (clocksAt ξ) (8*K*u*a)
      from fun h₀ h₁ => (hc ⟨h₀,h₁⟩).elim))).mono (by positivity)

end
end KPZ.EnvelopeBoxes
