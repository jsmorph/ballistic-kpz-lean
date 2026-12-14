module

public import KPZ.Packing.Direct
public import KPZ.StripTrials

@[expose] public section

namespace KPZ.Packing

open MeasureTheory Filter Topology Records
open scoped NNReal ENNReal Witness
noncomputable section

def bins (j : ℕ) : Finset ℤ := Finset.Icc (-(8*2^j)) (8*2^j)

def site (c : ℝ) (h : ℤ) (w i : ℕ) := ⌊c⌋ + (h + 30*i)*w

def Tried (c b K : ℝ) (j w : ℕ) (rs : List History) : Prop :=
  ∀ h ∈ bins j, ∃ i ∈ Finset.range (j^2), RareAt (site c h w i) b K w rs

variable {c b r K p : ℝ} {h : ℤ} {j k w n : ℕ} {rs : List History}

theorem bins_card (j : ℕ) : (bins j).card ≤ 17*2^j := by
  rw [bins,Int.card_Icc]
  have he : 0 < (2:ℤ)^j := by positivity
  have hc : (((17*2^j : ℕ)):ℤ) = 17*2^j := by push_cast; rfl
  omega

theorem separated (c : ℝ) (h : ℤ) (hw : 1 ≤ w) :
    Pairwise (fun i t => 2*(8*w) < |(site c h w i:ℝ) - site c h w t|) := by
  intro i t hi
  have hw' : 0 < (w:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hw
  simp only [site,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  rw [lt_abs]
  rcases lt_or_gt_of_ne hi with ht|ht
  · right
    have hh : (i:ℝ)+1 ≤ t := by exact_mod_cast (Nat.succ_le_of_lt ht)
    linarith [mul_le_mul_of_nonneg_right hh hw'.le]
  · left
    have hh : (t:ℝ)+1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt ht)
    linarith [mul_le_mul_of_nonneg_right hh hw'.le]

theorem choose_bin (c : ℝ) (hw : 1 ≤ w) (hj : 1 ≤ j) (hs : 2^j*w = 2^k)
    (hr : |r| ≤ 8*2^k) :
    ∃ h ∈ bins j, ∀ i ∈ Finset.range (j^2),
      |(site c h w i:ℝ) - (c+r)| ≤ 32*(↑(j^2*w:ℕ):ℝ) := by
  let h := ⌊r/w⌋
  have hp : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hw' : 0 < (w:ℝ) := by linarith
  have hs' : (2:ℝ)^j*w = 2^k := by exact_mod_cast hs
  have hl : (h:ℝ)*w ≤ r := (le_div_iff₀ hw').mp (Int.floor_le _)
  have hu : r < ((h:ℝ)+1)*w := (div_lt_iff₀ hw').mp (Int.lt_floor_add_one _)
  refine ⟨h,Finset.mem_Icc.mpr ⟨?_,?_⟩,?_⟩
  · apply Int.le_floor.mpr
    rw [le_div_iff₀ hw']
    push_cast
    linarith [(abs_le.mp hr).1]
  · have hh : (h:ℝ) ≤ 8*2^j := by
      apply le_of_mul_le_mul_right _ hw'
      linarith [(abs_le.mp hr).2]
    exact_mod_cast hh
  · intro i hi
    have hi' : (i:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast (Finset.mem_range.mp hi).le
    have hj' : (1:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast Nat.one_le_pow 2 j hj
    have hm := mul_le_mul_of_nonneg_right hj' hw'.le
    unfold site
    push_cast
    rw [abs_le]
    constructor <;> linarith [Int.floor_le c,Int.lt_floor_add_one c,
      mul_le_mul_of_nonneg_right hi' hw'.le,mul_nonneg (Nat.cast_nonneg i) hw'.le]

theorem Tried.near (h : Tried c b K j w rs) (hw : 1 ≤ w) (hj : 1 ≤ j)
    (hs : 2^j*w = 2^k) (hr : |r| ≤ 8*2^k) :
    ∃ z : ℝ, |z - (c+r)| ≤ 32*(↑(j^2*w:ℕ):ℝ) ∧ RareAt z b K w rs := by
  obtain ⟨t,ht,he⟩ := choose_bin c hw hj hs hr
  obtain ⟨i,hi,hf⟩ := h t ht
  exact ⟨_,he i hi,hf⟩

theorem bin_estimate (c : ℝ) (h : ℤ) (j : ℕ) (hw : 1 ≤ w)
    (hp : p < crossingChance b K w n) :
    ∀ᶠ B : Box in atTop, (grid 1 n).real {ω | ¬∃ i ∈ Finset.range (j^2),
      RareAt (site c h w i) b K w (slices ω B)} ≤ (1-p)^(j^2) := by
  let S := Finset.range (j^2)
  let A := rareSet 0 b K w n
  have ht := trial_misses 1 n n b (8*w) A S (fun _ => 0) (site c h w)
    (by simpa using separated c h hw) (by simp)
  have hu : crossingChance b K w n ≤ 1 :=
    (measureReal_mono (Set.subset_univ _) (measure_ne_top (grid 1 n) _)).trans_eq probReal_univ
  filter_upwards [(eventually_all_finset S).mpr fun i _ =>
    eventually_covers (site c h w i) b (8*w) n] with B hB
  apply le_trans _ (ht.le.trans ?_)
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [grid_consistent 1 n] with ω hc
    rintro hf i hi ⟨x,y,l,hh,hk⟩
    apply hf
    have hs := trial_hit hh
    rw [part_self] at hs
    exact ⟨i,hi,(rare_iff_mem (hB i hi) hc).mpr ⟨_,_,l,hs,hk⟩⟩
  · rw [show S.card = j^2 by simp [S]]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hu) (sub_le_sub_left hp.le 1) _

theorem tried_estimate (c : ℝ) (hw : 1 ≤ w) (hp : p < crossingChance b K w n)
    (hp' : p < 1) (hj : (1-p)^j ≤ 1/64) :
    ∀ᶠ B : Box in atTop, (grid 1 n).real {ω | ¬Tried c b K j w (slices ω B)} ≤ 17/(32:ℝ)^j := by
  let E := fun h : ℤ => fun B : Box => {ω : Fin n → Slice | ¬∃ i ∈ Finset.range (j^2),
    RareAt (site c h w i) b K w (slices ω B)}
  have hu : ∀ᶠ B : Box in atTop, (grid 1 n).real {ω | ¬Tried c b K j w (slices ω B)}
      ≤ (bins j).card * (1-p)^(j^2) := by
    apply aggregate_const _ _ E
    · intro B ω h
      change ¬Tried _ _ _ _ _ _ at h
      unfold Tried at h
      obtain ⟨t,ht⟩ := not_forall.mp h
      exact Set.mem_iUnion₂.mpr ⟨t,(not_imp.mp ht).1,(not_imp.mp ht).2⟩
    · exact fun h _ => bin_estimate c h j hw hp
  filter_upwards [hu] with B hB
  have hn := sub_nonneg.mpr hp'.le
  apply hB.trans
  apply (mul_le_mul_of_nonneg_right (show ((bins j).card:ℝ) ≤ 17*2^j by
    exact_mod_cast bins_card j) (pow_nonneg hn _)).trans
  rw [le_div_iff₀ (by positivity),pow_two j,pow_mul,mul_assoc,mul_assoc 17,
    ← mul_pow,← mul_pow]
  apply mul_le_of_le_one_right (by norm_num)
  exact pow_le_one₀ (by positivity) (by linarith)

end
end KPZ.Packing
