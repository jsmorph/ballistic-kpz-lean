module

public import KPZ.Superlinear.Strips

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

open Linear

variable {L : ℝ} {J : ℕ} {D : ℤ}

theorem room (A : Setup α) (J : ℕ) (hL : 0 < L) :
    ∃ D : ℤ, 0 < D ∧ ∀ᶠ i : ℕ in atTop, ∃ R : ℕ, L*Dyad.radius α (i+J) ≤ R ∧
      2*(R:ℤ) < D*step α i := by
  obtain ⟨D,hD⟩ := exists_int_gt (4*(L*2^J+1))
  have hd : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hD.le
  refine ⟨D,by exact_mod_cast hd,?_⟩
  filter_upwards [(radius_large A.alpha A.half).eventually_ge_atTop 2] with i hi
  let R := ⌈L*Dyad.radius α (i+J)⌉₊
  have hr := Dyad.radius_pos α (i+J)
  have ht : (R:ℝ) < L*Dyad.radius α (i+J)+1 := Nat.ceil_lt_add_one (by positivity)
  have hw : Dyad.radius α i / 2 ≤ (step α i:ℝ) := by
    unfold step
    linarith only [hi,Int.lt_floor_add_one (Dyad.radius α i)]
  have hy : Dyad.radius α (i+J) ≤ 2^J*Dyad.radius α i := by
    rw [Dyad.radius,Dyad.radius,pow_add,mul_comm ((2:ℝ)^i),mul_assoc]
    gcongr
    exact angle_anti (A.half.trans (by norm_num)) (Nat.le_add_right _ _)
  refine ⟨R,Nat.le_ceil _,?_⟩
  have hx : 2*(R:ℝ) < (D:ℝ)*step α i := by
    linarith only [ht,mul_le_mul_of_nonneg_left hy hL.le,hi,
      mul_lt_mul_of_pos_right hD (Dyad.radius_pos α i),mul_le_mul_of_nonneg_left hw hd.le]
  exact_mod_cast hx

theorem Linear.savings (F : Linear α) :
    ∃ J : ℕ, ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (D : ℤ), 0 < D ∧
      ∀ᶠ i in F.l, let t := duration (i+J)
                   (clocks t).real (miss (k := k) t (amplitude α i)
                     (fun j => multiple D j * step α i)) < ε := by
  obtain ⟨J,p,hp,h⟩ := F.return_saving
  obtain ⟨L,hL,hl⟩ := RoadLower.wall F.toSetup hp one_pos
  obtain ⟨D,hD,hr⟩ := room F.toSetup J (zero_lt_one.trans_le hL)
  refine ⟨J,?_⟩
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (sub_lt_self (1:ℝ) (half_pos hp))
  refine ⟨k,D,hD,?_⟩
  filter_upwards [F.touch,F.eventually h,F.eventually ((tendsto_add_atTop_nat J).eventually hl),
    F.eventually hr] with i hi h hl hr
  have ha := amplitude_pos α i
  have hv : Near α i := by
    rw [Near,← show amplitude α i = beta (2^i) from hi]
    exact le_mul_of_one_le_left ha.le (by norm_num)
  obtain ⟨R,hR,hd⟩ := hr
  have hu := hl R hR 0 _ (by linarith only [ha,amplitude_pos α (i+J)]) (h hv)
  rw [sub_neg_eq_add] at hu
  exact (miss_bound ha hu (disjoint hd)).trans_lt hk

end
end KPZ.Superlinear
