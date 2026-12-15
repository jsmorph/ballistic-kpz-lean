module

public import KPZ.Superlinear.Trial

@[expose] public section

namespace KPZ.Superlinear

open MeasureTheory Filter Topology Real
open Fields Calibration Fields.Contact PressureBlocks PressureBlocks.Dyad
open scoped NNReal ENNReal
noncomputable section

variable {α p q x y ε K : ℝ} {i j : ℕ}

open scoped Witness

variable {H h n k : ℕ} {D : Box} {x y : ℤ} {r s : ℝ}

def crosses (h n : ℕ) (x y : ℤ) (r : ℝ) : Set (Barrier.Sample H) :=
  link (block h n {x}) (block h n {y}) r

theorem reads (hh : h+n ≤ H) (x y : ℤ) (r : ℝ) :
    Reads (n := H) (Set.Ico h (h+n)) (crosses h n x y r) := by
  rw [crosses,link_union]
  apply Reads.iUnion
  intro u
  apply (read_deal (u.2.prop.1.2.trans hh) _ _).mono
  exact fun _ ht => ⟨u.1.prop.1.1.trans ht.1,ht.2.trans_le u.2.prop.1.2⟩

theorem within {i j : ℕ} (h₁ : h ≤ i) (h₂ : i+j ≤ h+n) :
    crosses (H := H) i j x y r ⊆ crosses h n x y r :=
  link_mono (fun _ ha => ⟨⟨h₁.trans ha.1.1,ha.1.2.trans h₂⟩,ha.2⟩)
    (fun _ hb => ⟨⟨h₁.trans hb.1.1,hb.1.2.trans h₂⟩,hb.2⟩) le_rfl

theorem repeat_trials (hp : p ≤ (law D n).real (crossing {x} {y} r))
    (hh : h+k*n ≤ H) :
    (grid 1 H).real (crosses h (k*n) x y r)ᶜ ≤ (1-p)^k := by
  induction k with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at hh
    rw [Nat.succ_mul,pow_succ]
    have ht : h+k*n ≤ H := by omega
    let A := crosses (H := H) h (k*n) x y r
    let B := crosses (H := H) (h+k*n) n x y r
    have ha : Reads (Set.Iio (h+k*n)) Aᶜ := (reads ht x y r).compl.mono (fun _ hs => hs.2)
    have hb : Reads (Set.Ici (h+k*n)) Bᶜ := (reads hh x y r).compl.mono (fun _ hs => hs.1)
    have he : (grid 1 H).real (Aᶜ ∩ Bᶜ) = (grid 1 H).real Aᶜ * (grid 1 H).real Bᶜ := by
      rw [measureReal_def,ha.indep hb ht,ENNReal.toReal_mul]
      rfl
    have hl : p ≤ (grid 1 H).real B := hp.trans (PressureBlocks.crossing_prob hh D _ _ _)
    have hr : (grid 1 H).real Bᶜ ≤ 1-p := by
      rw [probReal_compl_eq_one_sub (reads hh x y r).measurable]
      exact sub_le_sub_left hl _
    apply le_trans _ (he.trans_le (mul_le_mul (ih ht) hr measureReal_nonneg
      (measureReal_nonneg.trans (ih ht))))
    apply measureReal_mono _ (measure_ne_top _ _)
    exact fun _ hω =>
      ⟨fun hA => hω (within le_rfl (by omega) hA),
       fun hB => hω (within (by omega) (by omega) hB)⟩

end
end KPZ.Superlinear
