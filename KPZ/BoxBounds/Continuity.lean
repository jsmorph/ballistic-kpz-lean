module

public import KPZ.BoxBounds.Angles

@[expose] public section

namespace KPZ.BoxBounds

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open Calibration Fields PressureBlocks Barrier
noncomputable section

variable {n : ℕ} {t : ℝ≥0} {r a b A R u : ℝ} {x y : ℤ}

variable {η δ D C w z z' : ℝ}

open Comparison.Endpoint
variable {ε : ℝ}

def site (n : ℕ) (a x : ℝ) := ⌊x * widthAt n a⌋

def kernel (n : ℕ) (a : ℝ) (ω : Slice) (x y : ℝ) :=
  Q0 n (site n a x) (site n a y) ω / a

private def slope (n : ℕ) (a x y : ℝ) :=
  ((site n a y:ℝ) - site n a x) / n

private theorem site_abs (ha : Scale A n a) (hw : 1 ≤ widthAt n a)
    {x : ℝ} (hx : |x| ≤ R) :
    |(site n a x:ℝ)| ≤ (R+1)*widthAt n a := by
  have h := mul_le_mul_of_nonneg_right hx ha.width_pos.le
  rw [← abs_of_pos ha.width_pos,← abs_mul] at h
  unfold site
  rw [abs_le]
  rw [abs_le,abs_of_pos ha.width_pos] at h
  constructor <;> linarith [Int.floor_le (x * widthAt n a),Int.lt_floor_add_one (x * widthAt n a)]

private theorem slope_abs (ha : Scale A n a) (hw : 1 ≤ widthAt n a)
    {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |slope n a x y| ≤ (2*(R+1)) * width (a/n) := by
  have hn := zero_lt_one.trans_le ha.base
  rw [slope,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  apply (abs_sub _ _).trans
  have h := add_le_add (site_abs ha hw hy) (site_abs ha hw hx)
  unfold widthAt at h
  linarith only [h]

private theorem slope_diff (ha : Scale A n a)
    (hδ : 0 < δ) (hw : 4/δ ≤ widthAt n a)
    {x y x' y' : ℝ} (hd : |x-x'| + |y-y'| ≤ δ/2) :
    |slope n a x' y' - slope n a x y| ≤ δ * width (a/n) := by
  have hn := zero_lt_one.trans_le ha.base
  have hh := (div_le_iff₀' hδ).mp hw
  have hm := mul_le_mul_of_nonneg_right hd ha.width_pos.le
  rw [add_mul] at hm
  have he (u v : ℝ) : |(site n a v:ℝ) - site n a u| ≤ |u-v| * widthAt n a + 1 := by
    have hz := abs_le.mp (le_refl |u*widthAt n a-v*widthAt n a|)
    rw [← sub_mul,abs_mul,abs_of_pos ha.width_pos] at hz
    rw [abs_le]
    unfold site
    constructor <;> linarith [Int.floor_le (u * widthAt n a),Int.floor_le (v * widthAt n a),
      Int.lt_floor_add_one (u * widthAt n a),Int.lt_floor_add_one (v * widthAt n a)]
  rw [slope,slope,← sub_div,abs_div,abs_of_pos hn,div_le_iff₀ hn,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  have hg := add_le_add (he y y') (he x x')
  unfold widthAt at hg hh hm
  linarith only [hg,hh,hm]

private theorem approximate {ω : Slice}
    (ha : Scale A n a) (hw : 1 ≤ widthAt n a) (hR : 0 ≤ R)
    (hh : ∀ z, |z| ≤ (2*(R+1)+1)*width (a/n) → |z| ≤ 1/2 ∧ (n:ℝ) * loss z ≤ C*a ∧
      (n:ℝ) * loss z < (n:ℝ)^(3/4:ℝ))
    (hp : ∀ i ∈ band 0 ((R+1)*n), ∀ j ∈ band 0 ((R+1)*n),
      NearTest δ n i j (δ*(n:ℝ)^(45/100:ℝ)) ω)
    (hδ : 0 < δ) {x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |kernel n a ω x y * a - (n:ℝ) * loss (slope n a x y)| ≤ δ*(C*a) + δ*a := by
  have hn := zero_lt_one.trans_le ha.base
  have hw' := KPZ.width_pos (div_pos ha.pos hn)
  have hm (z : ℝ) (hz : |z| ≤ R) : site n a z ∈ band 0 ((R+1)*n) := by
    rw [mem_band,sub_zero]
    exact (site_abs ha hw hz).trans (mul_le_mul_of_nonneg_left ha.width_le (by linarith))
  obtain ⟨h₁,h₂,h₃⟩ := hh _ (show |slope n a x y| ≤ _ by linarith [slope_abs ha hw hx hy])
  have hl := hp _ (hm x hx) _ (hm y hy)
  rw [kernel,div_mul_cancel₀ _ ha.pos.ne']
  simp only [NearTest,shapeCost,NNReal.coe_natCast] at hl
  apply (hl h₁ h₃).trans
  exact add_le_add (mul_le_mul_of_nonneg_left h₂ hδ.le)
    (mul_le_mul_of_nonneg_left ha.lower hδ.le)

private theorem good (hR : 0 ≤ R) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, Except (clocks n) ((2*R+3)^2/n) (fun ω =>
      ∀ i ∈ band 0 ((R+1)*n), ∀ j ∈ band 0 ((R+1)*n),
        NearTest δ n i j (δ*(n:ℝ)^(45/100:ℝ)) ω) := by
  filter_upwards [relative hδ hδ' 3,eventually_ge_atTop 1] with n hr hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  let e := δ*(n:ℝ)^(45/100:ℝ)
  let D := band 0 ((R+1)*n)
  have h (i : ℤ) (_ : i ∈ D) (j : ℤ) (_ : j ∈ D) :
      Except (clocks n) (1/(n:ℝ)^3) (NearTest δ n i j e) := by
    have hu := (relabel_clocks (Equiv.addRight i) n).measureReal_preimage
      (nearTest_measurable (α := δ) n 0 (j-i) e).compl.nullMeasurableSet
    refine le_trans (le_trans ?_ hu.le) ((le_div_iff₀' (by positivity)).mpr (hr _))
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω hh
    apply hω
    simpa [NearTest,shapeCost,Q0_shift] using hh
  have hD : (D.card:ℝ) ≤ (2*R+3)*n := by
    apply (card_band _ (by positivity)).trans
    linarith only [hn']
  apply (Drift.all_except (fun i hi => Drift.all_except (h i hi))).mono
  apply le_trans (mul_le_mul hD (mul_le_mul_of_nonneg_right hD (by positivity))
    (by positivity) (by positivity))
  field_simp
  exact le_rfl

def oscillation (R δ ε : ℝ) (n : ℕ) (a : ℝ) :=
  {ω | ∃ x y x' y' : ℝ, |x| ≤ R ∧ |y| ≤ R ∧ |x'| ≤ R ∧ |y'| ≤ R ∧
    |x-x'| + |y-y'| ≤ δ ∧ ε < |kernel n a ω x y - kernel n a ω x' y'|}

theorem oscillation_bound (A : ℝ) (hR : 0 ≤ R) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ a, Scale A n a →
      (clocks n).real (oscillation R δ ε n a) ≤ (2*R+3)^2/n := by
  obtain ⟨C,hC,h⟩ := shape_window A (show 1 ≤ 2*(R+1)+1 by linarith)
  let δ := min (1/2) (ε/(3*C+2))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/2 := min_le_left _ _
  have hδε : δ*(3*C+2) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [good hR hδ hδ',h,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (width_large (4/δ))] with n hg hn hw a ha
  apply le_trans _ hg
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨x,y,x',y',hx,hy,hx',hy',hd,hf⟩ hp
  have hw₀ := hw _ _ ha
  have hw₁ : 1 ≤ widthAt n a :=
    le_trans ((le_div_iff₀ hδ).mpr (by linarith)) hw₀
  have hs := hn a ha
  have hv := zero_lt_one.trans_le ha.base
  have ht := KPZ.width_pos (div_pos ha.pos hv)
  have h₁ := abs_le.mp (approximate ha hw₁ hR hs hp hδ hx hy)
  have h₂ := abs_le.mp (approximate ha hw₁ hR hs hp hδ hx' hy')
  have h₃ := slope_diff ha hδ hw₀ hd
  have h₄ := loss_change ht (slope_abs ha hw₁ hx hy) hs hv hδ (by linarith) h₃
  rw [abs_sub_comm] at h₃
  have h₅ := loss_change ht (slope_abs ha hw₁ hx' hy') hs hv hδ (by linarith) h₃
  have h₆ := mul_le_mul_of_nonneg_right hδε ha.pos.le
  apply not_le.mpr hf
  apply le_of_mul_le_mul_right _ ha.pos
  rw [← abs_of_pos ha.pos,← abs_mul,abs_of_pos ha.pos,abs_le]
  constructor <;> linarith only [h₁,h₂,h₄,h₅,h₆]

theorem measurable_oscillation (R δ ε : ℝ) (n : ℕ) (a : ℝ) :
    MeasurableSet (oscillation R δ ε n a) := by
  let D := {p : ℤ × ℤ × ℤ × ℤ | ∃ x y x' y' : ℝ,
    |x| ≤ R ∧ |y| ≤ R ∧ |x'| ≤ R ∧ |y'| ≤ R ∧ |x-x'| + |y-y'| ≤ δ ∧
    (site n a x,site n a y,site n a x',site n a y') = p}
  have h : oscillation R δ ε n a = ⋃ p ∈ D, {ω |
      ε < |Q0 n p.1 p.2.1 ω / a - Q0 n p.2.2.1 p.2.2.2 ω / a|} := by
    ext ω
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨x,y,x',y',hx,hy,hx',hy',hd,he⟩
      exact ⟨_,⟨x,y,x',y',hx,hy,hx',hy',hd,rfl⟩,he⟩
    · rintro ⟨_,⟨x,y,x',y',hx,hy,hx',hy',hd,rfl⟩,he⟩
      exact ⟨x,y,x',y',hx,hy,hx',hy',hd,he⟩
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable D) fun p _ => measurableSet_lt measurable_const
    (((measurable_Q0 _ _ _).div_const _).sub ((measurable_Q0 _ _ _).div_const _)).abs

theorem continuity {s : ℕ → ℕ} {m : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) (hm : ∀ᶠ i in atTop, Scale A (s i) (m i))
    (hR : 0 ≤ R) (he : 0 < ε) :
    Tendsto (fun d : ℝ => limsup (fun i =>
        (clocks (s i)).real (oscillation R d ε (s i) (m i))) atTop)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ,hδ,h⟩ := oscillation_bound A hR he
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with d hd
  symm
  apply Tendsto.limsup_eq
  have ht : Tendsto (fun i => (2*R+3)^2/(s i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [hm,hs.eventually h] with i hi hu
  apply le_trans _ (hu _ hi)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨x,y,x',y',hx,hy,hx',hy',hxy,hω⟩
  exact ⟨x,y,x',y',hx,hy,hx',hy',hxy.trans (le_of_lt hd),hω⟩

end

end KPZ.BoxBounds
