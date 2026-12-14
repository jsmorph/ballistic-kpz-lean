module

public import KPZ.Records.Connector

@[expose] public section

namespace KPZ.Packing

open MeasureTheory Filter Topology Records
open scoped NNReal ENNReal Witness
noncomputable section

open Real

def directSpeed (b : ℝ) := (1+|b|)/2

def Direct (c b : ℝ) (L n : ℕ) (rs : List History) : Prop :=
  ∀ x ∈ band c (50*L), ∀ y ∈ band (c+b*n) (50*L),
    |(y:ℝ)-x| ≤ directSpeed b*n → Cross x b (16*n) rs x y 0

variable {b c p : ℝ} {x y : ℤ} {L n H a : ℕ}

theorem directSpeed_lt_one (hb : |b| < 1) : directSpeed b < 1 := by unfold directSpeed; linarith
theorem abs_lt_directSpeed (hb : |b| < 1) : |b| < directSpeed b := by unfold directSpeed; linarith

theorem reaches_estimate {q : ℝ} (hq : q < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ, |(y:ℝ)-x| ≤ q*n →
      (historyLaw (window x (10*n)) n).real {r | ¬Short.reaches x y 0 r} ≤ 1/(n:ℝ)^88 := by
  obtain ⟨C,_,hC⟩ := interior_scores hq (by norm_num : (0:ℝ) < 89)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hu := (ht.const_div_atTop C).add ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 88).comp ht)
  rw [zero_add] at hu
  filter_upwards [ht.eventually (eventually_ge_atTop 2),hu.eventually_le_const zero_lt_one,
    ht.eventually (shapeError_eventually C (sub_pos.mpr hq))] with n hn he hs x y hxy
  have hp : 0 < (n:ℝ) := by linarith
  have hd : |((y-x:ℤ):ℝ)| ≤ q*n := by rwa [Int.cast_sub]
  have hm := hd.trans (mul_le_of_le_one_left hp.le hq.le)
  have hk : 0 + C*shapeError n ≤ scoreShape (y-x:ℤ) n :=
    le_trans (by linarith) (scoreShape_spec hp hm).1
  have h := hC n (by simpa only [NNReal.coe_natCast] using hn)
  rw [NNReal.coe_natCast,rpow_neg hp.le,
    show (89:ℝ) = ((89:ℕ):ℝ) by norm_num,rpow_natCast,← div_eq_mul_inv] at h
  apply (Short.reaches_bound hd hk).trans
  apply (add_le_add h le_rfl).trans
  rw [le_div_iff₀ (by positivity),add_mul,show C / (n:ℝ)^89 * n^88 = C/n by
    rw [pow_succ]
    field_simp,mul_comm (exp _)]
  exact he

theorem direct_of_reaches (hb : |b| < 1) (hn : 1 ≤ n) {rs : List History} (hl : rs.length = n)
    (hxy : |(y:ℝ)-x| ≤ directSpeed b*n)
    (h : Short.reaches x y 0 (restrict (window x (10*n)) rs.flatten)) :
    Cross x b (16*n) rs x y 0 := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨k,hk,_⟩ := h
  refine ⟨by simp,?_,?_⟩
  · have hm := hxy.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) (directSpeed_lt_one hb).le)
    have ht : |b*n| ≤ (n:ℝ) := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hb.le
    rw [mem_band,hl,abs_le]
    rw [abs_le] at hm ht
    constructor <;> linarith
  · have hs (i : ℕ) (hi : i < rs.length) : window x (10*n) ⊆ band ((x:ℝ)+b*i) (16*n) := by
      have hh := Short.window_in_band (x:ℝ) hb (s := 2*n) (m := n)
        (by linarith) le_rfl (show i ≤ n by omega)
      simpa [← mul_assoc,show (8:ℝ)*2 = 16 by norm_num] using hh
    obtain ⟨w,hw,hy,_⟩ := hk.mono (Short.restrict_flatten hs)
    exact ⟨w,hw,hy,Nat.zero_le _⟩

theorem pair_estimate (hb : |b| < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ, |(y:ℝ)-x| ≤ directSpeed b*n →
      ∀ᶠ B : Box in atTop, (grid 1 n).real {ω | ¬Cross x b (16*n) (slices ω B) x y 0}
        ≤ 1/(n:ℝ)^88 := by
  filter_upwards [eventually_ge_atTop 1,reaches_estimate (directSpeed_lt_one hb)] with n hn hr x y hxy
  filter_upwards [eventually_ge_atTop (window x (10*n))] with B hB
  have hl : MeasurePreserving (restrict (window x (10*n)))
      (historyLaw B n) (historyLaw (window x (10*n)) n) := ⟨.of_discrete,restrict_historyLaw hB n⟩
  have hf := flatten_ticks 1 n B
  rw [mul_one] at hf
  have h := hr x y hxy
  rw [← (hl.comp (hf.comp (grid_slices 1 n B))).measureReal_preimage
    MeasurableSet.of_discrete.nullMeasurableSet] at h
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h
  exact fun ω hn' hr' => hn' (direct_of_reaches hb hn (slices_length ω B) hxy hr')

theorem part_estimate {P : List History → Prop} (ha : a+n ≤ H)
    (hp : ∀ᶠ B : Box in atTop, (grid 1 n).real {ω | ¬P (slices ω B)} ≤ p) :
    ∀ᶠ B : Box in atTop, (grid 1 H).real {ω | ¬P (((slices ω B).drop a).take n)} ≤ p := by
  filter_upwards [hp] with B hB
  rw [← (part_grid 1 ha).measureReal_preimage (s := {ω | ¬P (slices ω B)})
    ((MeasurableSet.of_discrete (s := {rs | ¬P rs})).preimage
      (grid_slices 1 n B).measurable).nullMeasurableSet] at hB
  simpa [Set.preimage_ofPred_eq,slices_part ha] using hB

theorem aggregate {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset ι) (E : ι → Box → Set Ω) (δ : ι → ℝ) {F : Box → Set Ω}
    (hF : ∀ B, F B ⊆ ⋃ i ∈ S, E i B)
    (he : ∀ i ∈ S, ∀ᶠ B : Box in atTop, μ.real (E i B) ≤ δ i) :
    ∀ᶠ B : Box in atTop, μ.real (F B) ≤ ∑ i ∈ S, δ i := by
  filter_upwards [(eventually_all_finset S).mpr he] with B hB
  exact (measureReal_mono (hF B) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hB))

theorem aggregate_const {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset ι) (E : ι → Box → Set Ω) (δ : ℝ) {F : Box → Set Ω}
    (hF : ∀ B, F B ⊆ ⋃ i ∈ S, E i B)
    (he : ∀ i ∈ S, ∀ᶠ B : Box in atTop, μ.real (E i B) ≤ δ) :
    ∀ᶠ B : Box in atTop, μ.real (F B) ≤ S.card * δ := by
  simpa [nsmul_eq_mul] using aggregate μ S E (fun _ => δ) hF he

theorem direct_estimate (hb : |b| < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, 1 ≤ L → ∀ c : ℝ, ∀ᶠ B : Box in atTop,
      (grid 1 n).real {ω | ¬Direct c b L n (slices ω B)} ≤ (101*L:ℝ)^2 * (1/(n:ℝ)^88) := by
  filter_upwards [pair_estimate hb] with n hn L hL c
  let S := (band c (50*L) ×ˢ band (c+b*n) (50*L)).filter fun z =>
    |(z.2:ℝ)-z.1| ≤ directSpeed b*n
  let E := fun z : ℤ × ℤ => fun B : Box =>
    {ω : Fin n → Slice | ¬Cross z.1 b (16*n) (slices ω B) z.1 z.2 0}
  have hc (a : ℝ) : ((band a (50*L)).card : ℝ) ≤ 101*L :=
    (card_band a (by positivity)).trans (by linarith [show (1:ℝ) ≤ L by exact_mod_cast hL])
  have hs : (S.card:ℝ) ≤ (101*L:ℝ)^2 := by
    apply le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _))
    rw [Finset.card_product,Nat.cast_mul,pow_two]
    exact mul_le_mul (hc _) (hc _) (Nat.cast_nonneg _) (by positivity)
  suffices hu : ∀ᶠ B : Box in atTop, (grid 1 n).real {ω | ¬Direct c b L n (slices ω B)}
      ≤ S.card * (1/(n:ℝ)^88) from hu.mono fun _ h =>
    h.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  apply aggregate_const _ S E
  · intro B ω h
    change ¬Direct _ _ _ _ _ at h
    unfold Direct at h
    push Not at h
    obtain ⟨x,hx,y,hy,hxy,hf⟩ := h
    exact Set.mem_iUnion₂.mpr ⟨(x,y),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩,hf⟩
  · intro z hz
    exact hn _ _ (Finset.mem_filter.mp hz).2

theorem direct_cost {k j : ℕ} (hL : L ≤ (2^k)^3) (hj : j ≤ k) (hn : 2^cutoff k ≤ n) :
    (101*L:ℝ)^2 * (1/(n:ℝ)^88) ≤ 101^2/(32:ℝ)^j := by
  have hs : 2^k ≤ n^8 := by
    apply le_trans _ (Nat.pow_le_pow_left hn 8)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold cutoff
    omega
  have hj' : 32^j ≤ ((2:ℕ)^k)^5 := by
    rw [show (32:ℕ) = 2^5 by decide,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ : L^2 * 32^j ≤ n^88 := by
    calc
      _ ≤ ((2^k)^3)^2 * (2^k)^5 := Nat.mul_le_mul (Nat.pow_le_pow_left hL _) hj'
      _ = (2^k)^11 := by rw [← pow_mul,← pow_add]
      _ ≤ (n^8)^11 := Nat.pow_le_pow_left hs _
      _ = n^88 := by rw [← pow_mul]
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) (by positivity)

structure DirectScale (b : ℝ) (k : ℕ) : Prop where
  slack : ∀ n : ℕ, 2^cutoff k ≤ n → 2 ≤ (directSpeed b - |b|)*n
  estimate : ∀ n : ℕ, 2^cutoff k ≤ n → ∀ L j : ℕ, 1 ≤ L → L ≤ (2^k)^3 → j ≤ k →
    ∀ c : ℝ, ∀ᶠ B : Box in atTop,
      (grid 1 n).real {ω | ¬Direct c b L n (slices ω B)} ≤ 101^2/(32:ℝ)^j

theorem eventually_direct (hb : |b| < 1) : ∀ᶠ k : ℕ in atTop, DirectScale b k := by
  have ht : Tendsto cutoff atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop (8*N)] with k hk
    unfold cutoff
    omega
  have hc := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)).comp ht
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (sub_pos.mpr (abs_lt_directSpeed hb))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((he.eventually (eventually_ge_atTop 2)).and
    (direct_estimate hb))
  filter_upwards [hc.eventually (eventually_ge_atTop N)] with k hk
  refine ⟨fun n hn => (hN n (hk.trans hn)).1,?_⟩
  intro n hn L j hL hu hj c
  filter_upwards [(hN n (hk.trans hn)).2 L hL c] with B hB
  exact hB.trans (direct_cost hu hj hn)

end
end KPZ.Packing
