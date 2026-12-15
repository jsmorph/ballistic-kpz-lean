module

public import KPZ.FreeWindow.Shift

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

def Translated (b m a c R z d : ℝ) : Set Timeline :=
  timeShift a ⁻¹' {ξ | Fixed (clocksAt ξ) b c R 0 d (fun i l => loss b m i l d < -z)}

theorem translated_law (b m a c R z : ℝ) (hd : 0 ≤ d) :
    process.real (Translated b m a c R z d) =
      process.real {ξ | Fixed (clocksAt ξ) b c R 0 d (fun i l => loss b m i l d < -z)} :=
  (timeShift_law a).measureReal_preimage (measurable_fixed hd b c R (fun i l => loss b m i l d < -z))

theorem measurable_translated (b m a c R z : ℝ) (hd : 0 ≤ d) :
    NullMeasurableSet (Translated b m a c R z d) process :=
  (measurable_fixed hd b c R (fun i l => loss b m i l d < -z)).preimage (timeShift_law a).quasiMeasurePreserving

theorem fast_compare (hw : Regular w) (ht : Simple w) (hb : |b| < 1)
    (hB : Covers B c b (R+2) ⌈d⌉₊) (hR : R+3 ≤ A) (hd : 0 ≤ d)
    (hz : u+|profile b-m*b| ≤ z)
    (h : Fixed w b c R 0 d (fun i l => loss b m i l d < -z)) :
    Fast ⌊c⌋ b A (-m) ((profile b-m*b)*(⌈d⌉₊:ℝ)+u) (slices (blocks w 0 ⌈d⌉₊) B) := by
  obtain ⟨i,P,hp,hx,hl⟩ := h
  have ha := Nat.le_ceil d
  have he := Nat.ceil_lt_add_one hd
  have h₁ := full_cross hw ht hb le_rfl hB hd ha he hp hx
  refine ⟨_,_,_,h₁.widen ?_,?_⟩
  · intro j _
    rw [add_sub_add_right_eq_sub,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le c))]
    linarith [Int.lt_floor_add_one c]
  have h₂ := mul_le_mul (le_abs_self (profile b-m*b))
    (show (⌈d⌉₊:ℝ)-d ≤ 1 by linarith) (sub_nonneg.mpr ha) (abs_nonneg _)
  change loss b m i (P d) d < -z at hl
  unfold loss at hl
  unfold gain site
  linarith only [h₂,hz,hl]

theorem translated_bound (hb : |b| < 1) (hR : R+3 ≤ A) (hd : 0 ≤ d)
    (hz : u+|profile b-m*b| ≤ z) (a c : ℝ) :
    process.real (Translated b m a c R z d) ≤
      stripProb 1 ⌈d⌉₊ 0 b A
        (fastSet 0 b A (-m) ((profile b-m*b)*(⌈d⌉₊:ℝ)+u) ⌈d⌉₊) := by
  obtain ⟨B,hB,hB'⟩ := ((eventually_covers c b (R+2) ⌈d⌉₊).and
    (eventually_covers ⌊c⌋ b A ⌈d⌉₊)).exists
  rw [translated_law _ _ _ _ _ _ hd,← stripProb_shift _ _ ⌊c⌋,stripProb_fast _ hB']
  apply le_trans _ (ENNReal.toReal_mono (measure_ne_top _ _)
    ((blocks_law le_rfl ⌈d⌉₊).measure_preimage_le _))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [regular_history,simple_ae history exact_history regular_history] with ξ hw ht
  exact fast_compare hw ht hb hB hR hd hz

theorem translated_small (hb : |b| < 1) (hm : m = slopePlus b ∨ m = slopeMinus b)
    (hR : 0 < R) (hC : 0 < C) (he : 0 < ε) (hq : 0 < q) :
    ∀ᶠ s : ℝ in atTop, ∀ d : ℝ, 0 < d → d ≤ C*s^3 → ∀ a c : ℝ,
      process.real (Translated b m a c (R*s) (ε*s) d) < q := by
  have hf := fast_strip hb hm (R+3) (C+1) (ε/4) q (by positivity) (by positivity)
    (by positivity) hq
  have ht : Tendsto (fun s : ℝ => ⌈s⌉₊) atTop atTop := tendsto_nat_ceil_atTop
  filter_upwards [ht.eventually hf,eventually_ge_atTop 1,
    eventually_ge_atTop (2*|profile b-m*b|/ε)] with s hs h₀ h₁ d hd hd' a c
  have hk := Nat.le_ceil s
  have hk' := Nat.ceil_lt_add_one (zero_le_one.trans h₀)
  have hr : R*s+3 ≤ (R+3)*(⌈s⌉₊:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hk hR.le]
  have hz : ε/4*(⌈s⌉₊:ℝ)+|profile b-m*b| ≤ ε*s := by
    linarith [(div_le_iff₀ he).mp h₁,mul_lt_mul_of_pos_left hk' he,
      mul_le_mul_of_nonneg_left h₀ he.le]
  have hn : (⌈d⌉₊:ℝ) ≤ (C+1)*(⌈s⌉₊:ℝ)^3 := by
    have hc : C*s^3 ≤ C*(⌈s⌉₊:ℝ)^3 := by gcongr
    linarith [Nat.ceil_lt_add_one hd.le,one_le_pow₀ (n := 3) (h₀.trans hk)]
  have hg := hs ⌈d⌉₊ (Nat.succ_le_of_lt (Nat.ceil_pos.mpr hd)) hn 1 (by norm_num) le_rfl
  simp only [NNReal.coe_one,mul_one] at hg
  exact (translated_bound hb hr hd.le hz a c).trans_lt hg

theorem lemma_5_2 {α : Type*} {l : Filter α} {s t : α → ℝ}
    (hb : |b| < 1) (hm : m = slopePlus b ∨ m = slopeMinus b)
    (hR : 0 < R) (hC : 0 < C) (he : 0 < ε) (hs : Tendsto s l atTop)
    (ht : ∀ᶠ j in l, 0 < t j ∧ t j ≤ C*(s j)^3) (a c : α → ℝ) :
    Tendsto (fun j => process.real (Translated b m (a j) (c j) (R*s j) (ε*s j) (t j)))
      l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun q hq => Eventually.of_forall fun _ =>
    hq.trans_le measureReal_nonneg,fun q hq => ?_⟩
  filter_upwards [ht,hs.eventually (translated_small hb hm hR hC he hq)] with j hj h
  exact h _ hj.1 hj.2 _ _

end
end KPZ.FreeWindow
