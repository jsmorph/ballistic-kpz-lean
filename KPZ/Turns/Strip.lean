module

public import KPZ.Turns.Confinement

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

structure Strip where
  a : ℤ
  b : ℤ
  w : ℤ
  hw : 0 < w
  S : Set ℤ
  U : Set ℤ
  hS : S ⊆ Set.Icc a (a+w)
  hU : U ⊆ Set.Icc (b-w) b

namespace Strip

variable (R : Strip) {n k : ℕ} {a θ : ℝ} {x y : ℤ} {r : History}

def box := Finset.Icc R.a R.b

def data (r : History) (k : ℕ) := ∃ x ∈ R.S, ∃ y ∈ R.U, Leg r x y k

theorem data_le (h : R.data r k) : k ≤ r.length := by
  obtain ⟨x,_,_,_,w,hw,_,hs⟩ := h
  have hh := decision_bound x w
  exact hs.trans (le_trans (by omega) hw.length_le)

open Classical in
def rank (r : History) := Nat.findGreatest (R.data r) r.length

theorem le_rank (hx : x ∈ R.S) (hy : y ∈ R.U) (h : Leg r x y k) : k ≤ R.rank r := by
  classical
  have hh : R.data r k := ⟨x,hx,y,hy,h⟩
  exact Nat.le_findGreatest (R.data_le hh) hh

theorem attained (h : 0 < R.rank r) : R.data r (R.rank r) := by
  classical
  by_cases he : ∃ k, R.data r k
  · obtain ⟨k,hk⟩ := he
    exact Nat.findGreatest_spec (R.data_le hk) hk
  have hz : R.rank r = 0 := by
    unfold rank
    exact Nat.findGreatest_eq_zero_iff.mpr (fun k _ _ hk => he ⟨k,hk⟩)
  omega

theorem select (r : History) :
    ∃ q : ℤ × ℤ, q.1 ∈ Set.Icc R.a (R.a+R.w) ∧ q.2 ∈ Set.Icc (R.b-R.w) R.b ∧
      (0 < R.rank r → Leg r q.1 q.2 (R.rank r)) := by
  by_cases h : 0 < R.rank r
  · obtain ⟨x,hx,y,hy,hk⟩ := R.attained h
    exact ⟨(x,y),R.hS hx,R.hU hy,fun _ => hk⟩
  exact ⟨(R.a,R.b),⟨le_rfl,le_add_of_nonneg_right R.hw.le⟩,
    ⟨sub_le_self _ R.hw.le,le_rfl⟩,fun hh => False.elim (h hh)⟩

def start (r : History) := (R.select r).choose.1
def stop (r : History) := (R.select r).choose.2

theorem start_mem (r : History) : R.start r ∈ Set.Icc R.a (R.a+R.w) := (R.select r).choose_spec.1
theorem stop_mem (r : History) : R.stop r ∈ Set.Icc (R.b-R.w) R.b := (R.select r).choose_spec.2.1

theorem selected (h : 0 < R.rank r) : Leg r (R.start r) (R.stop r) (R.rank r) :=
  (R.select r).choose_spec.2.2 h

def yieldAt (n : ℕ) (a M : ℝ) (r : History) :=
  max (((R.rank r:ℝ)-speed*n)/a) (-M)

theorem floor (n : ℕ) (a M : ℝ) (r : History) : -M ≤ R.yieldAt n a M r :=
  le_max_right _ _

theorem positive_rank (ha : 0 < a) (hn : M*a ≤ speed*n) (h : -M < R.yieldAt n a M r) :
    0 < R.rank r ∧ a*R.yieldAt n a M r = (R.rank r:ℝ)-speed*n := by
  have hh : -M < ((R.rank r:ℝ)-speed*n)/a := (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  constructor
  · exact Nat.cast_pos (α := ℝ) |>.mp (by linarith only [(lt_div_iff₀ ha).mp hh,hn])
  rw [yieldAt,max_eq_left hh.le,mul_div_cancel₀ _ ha.ne']

theorem entry_upper (ha : 0 < a) (hθ : 0 < θ) (M : ℝ) (n : ℕ) (r : History) :
    entry n (θ/a) R.S R.U r ≤ factor (θ*R.yieldAt n a M r) := by
  unfold entry
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun k => iSup_le fun hk => ?_
  rw [gain,div_mul_eq_mul_div,mul_div_assoc]
  apply factor_mono
  apply mul_le_mul_of_nonneg_left _ hθ.le
  exact le_trans (div_le_div_of_nonneg_right
    (sub_le_sub_right (Nat.cast_le.mpr (R.le_rank hx hy hk)) _) ha.le) (le_max_left _ _)

theorem entry_lower (ha : 0 < a) (hθ : 0 < θ) (hM : 0 < M) (n : ℕ) (r : History) :
    factor (θ*R.yieldAt n a M r) ≤ 1+entry n (θ/a) R.S R.U r := by
  by_cases h : R.yieldAt n a M r ≤ 0
  · exact (factor_mono (mul_nonpos_of_nonneg_of_nonpos hθ.le h)).trans
      (by rw [factor_zero]; exact le_add_of_nonneg_right zero_le)
  have he : 0 < ((R.rank r:ℝ)-speed*n)/a :=
    (lt_max_iff.mp (lt_of_not_ge h)).resolve_right (by linarith)
  have hs := speed_pos
  have hk : 0 < R.rank r := by
    exact Nat.cast_pos (α := ℝ) |>.mp (by
      linarith only [(lt_div_iff₀ ha).mp he,mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) n)])
  obtain ⟨x,hx,y,hy,hl⟩ := R.attained hk
  apply le_trans _ (le_add_of_nonneg_left zero_le)
  refine le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy
    (le_iSup_of_le (R.rank r) (le_iSup_of_le hl ?_)))))
  rw [gain,yieldAt,max_eq_left (by linarith),div_mul_eq_mul_div,mul_div_assoc]

end Strip

end
end KPZ.Turns
