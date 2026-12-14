module

public import KPZ.Barrier.Lower

@[expose] public section

namespace KPZ.Barrier

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Calibration

variable {n i j m L : ℕ} {ω : Sample n} {Z : Zone} {x y l u : ℤ}
  {E c v : ℝ}

theorem shape_dist {t : ℝ≥0} (x y : ℤ) :
    shapeCost t x y = t*loss (dist x y/t) := by
  rw [shapeCost,← loss_abs,abs_div,abs_of_nonneg t.coe_nonneg,dist]

theorem shape_round {t : ℝ≥0} (ht : 10 ≤ (t:ℝ)) (hv : 0 ≤ v) (hv' : v ≤ 5/8)
    (hd : dist x y ≤ v*t + 1) :
    shapeCost t x y ≤ t * loss v + 40 := by
  have ht' : 0 < (t:ℝ) := by linarith
  have hh : v+1/(t:ℝ) ≤ 3/4 := by
    have h₁ : 1/(t:ℝ) ≤ 1/10 := (div_le_div_of_nonneg_left zero_le_one (by norm_num) ht)
    linarith
  have hs : dist x y / t ≤ v+1/(t:ℝ) := by
    rw [div_le_iff₀ ht',add_mul,div_mul_cancel₀ _ ht'.ne']
    exact hd
  have hn : 0 ≤ dist x y / t := div_nonneg (dist_nonneg _ _) ht'.le
  have he := loss_mono ⟨hn,by linarith⟩ ⟨hn.trans hs,by linarith⟩ hs
  have hk := loss_change (x := v) (y := v+1/(t:ℝ))
    (by rw [abs_of_nonneg hv];linarith) (by rw [abs_of_nonneg (hn.trans hs)]; exact hh)
  rw [add_sub_cancel_left,abs_of_pos (by positivity : 0 < 1/(t:ℝ))] at hk
  rw [shape_dist]
  refine (mul_le_mul_of_nonneg_left (he.trans hk) ht'.le).trans ?_
  rw [mul_add,mul_left_comm (t:ℝ) (4*speed),mul_one_div,div_self ht'.ne']
  linarith [speed_ten]

theorem inset_mem {r : ℕ} (hx : x ∈ Finset.Icc (l+r) (u-r)) : x ∈ Finset.Icc l u := by
  rw [Finset.mem_Icc] at hx ⊢
  omega

def inner (l u : ℤ) (m : ℕ) : Box :=
  Finset.Icc (l+↑(30*m : ℕ)) (u-↑(30*m : ℕ))

theorem Panels.short_connect (h : Panels Z m L E c ω) (a : Parameters Z m L E c)
    (hz : Z.domain = Finset.Icc l u)
    (hij : i ≤ j) (hj : j ≤ n) (hL : j ≤ i+L)
    (ht : (m:ℝ) ≤ span i j) (ht' : span i j ≤ 2*(m:ℝ))
    (hx : x ∈ inner l u m) (hy : y ∈ inner l u m)
    (hv : 0 ≤ v) (hv' : v ≤ 5/8) (hd : dist x y ≤ v*span i j+1) :
    Connect Z ω i j x y (span i j * loss v + (E+40)) := by
  have h₀ : 10 ≤ span i j := a.large.trans ht
  have h₁ : dist x y ≤ 0.9*span i j := by
    linarith only [h₀,hd,mul_le_mul_of_nonneg_right hv' (show 0 ≤ span i j by linarith)]
  rw [span_eq hij] at h₀ h₁ ht ht' hd ⊢
  have hg := h.good i j hij hj hL x (hz.symm ▸ inset_mem hx)
  obtain ⟨ha,hq⟩ := AccuratePair.iff.mp (hg.accurate ht y h₁)
  obtain ⟨k,hk⟩ := WithBot.ne_bot_iff_exists.mp ha
  obtain ⟨A,p,hp,he,hs⟩ := score_has_path hk.symm
  have hb : window x p.length ⊆ Z.domain := by
    rw [hz]
    apply Finset.Subset.trans _ (inset_band hx)
    intro z hh
    rw [mem_band,Nat.cast_mul,Nat.cast_ofNat]
    exact (window_dist hh).trans ((hg.bound.length hp).trans (by linarith))
  have hl := path_view (slab_consistent h.coherent hij hj) hp hb
  rw [he,hs] at hl
  apply (connect_of_leg h.coherent (h.departure a) hij hj (hz.symm ▸ inset_mem hy) hl).mono
  rw [span_eq hij]
  rw [Q0,score0_eq hk.symm] at hq
  linarith only [(abs_le.mp hq).2,shape_round h₀ hv hv' hd]

theorem round_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ∈ Finset.Icc l u) (hy : y ∈ Finset.Icc l u)
    (hd : dist x y ≤ a+b) :
    ∃ z ∈ Finset.Icc l u, dist x z ≤ a+1 ∧ dist z y ≤ b := by
  have hc := Nat.le_ceil a
  have hh := (Nat.ceil_lt_add_one ha).le
  rw [Finset.mem_Icc] at hx hy
  rw [dist,abs_le] at hd
  rcases le_total x y with he|he
  · refine ⟨min y (x+⌈a⌉₊),Finset.mem_Icc.mpr (by omega),?_⟩
    have hh' : (x:ℝ) ≤ y := by exact_mod_cast he
    rw [dist,dist,Int.cast_min,Int.cast_add,Int.cast_natCast,abs_le,abs_le]
    rcases le_total (y:ℝ) (x+⌈a⌉₊:ℝ) with h|h
    · rw [min_eq_left h]
      constructor <;> constructor <;> linarith
    rw [min_eq_right h]
    constructor <;> constructor <;> linarith
  refine ⟨max y (x-⌈a⌉₊),Finset.mem_Icc.mpr (by omega),?_⟩
  have hh' : (y:ℝ) ≤ x := by exact_mod_cast he
  rw [dist,dist,Int.cast_max,Int.cast_sub,Int.cast_natCast,abs_le,abs_le]
  rcases le_total (x-⌈a⌉₊:ℝ) (y:ℝ) with h|h
  · rw [max_eq_left h]
    constructor <;> constructor <;> linarith
  rw [max_eq_right h]
  constructor <;> constructor <;> linarith

theorem Panels.interpolate {i : ℕ} {x : ℤ} (h : Panels Z m L E c ω) (a : Parameters Z m L E c)
    (hz : Z.domain = Finset.Icc l u)
    (hij : i ≤ j) (hj : j ≤ n) (hL : j ≤ i+L)
    (ht : (m:ℝ) ≤ span i j)
    (hx : x ∈ inner l u m) (hy : y ∈ inner l u m)
    (hv : 0 ≤ v) (hv' : v ≤ 5/8) (hd : dist x y ≤ v*span i j) :
    Connect Z ω i j x y (span i j * loss v + span i j * ((E+40)/m)) := by
  have hm : 0 < m := by have := a.regular; omega
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : 0 ≤ E+40 := by linarith [a.valid]
  have htoll : (m:ℝ)*((E+40)/m) = E+40 := mul_div_cancel₀ _ hm'.ne'
  rcases le_or_gt (span i j) (2*m) with ht'|ht'
  · apply (h.short_connect a hz hij hj hL ht ht' hx hy hv hv' (by linarith)).mono
    exact add_le_add_right (htoll.ge.trans
      (mul_le_mul_of_nonneg_right ht (div_nonneg he hm'.le))) _
  have h₁ : span i (i+m) = m := by simp [span]
  have h₂ : span i j = m+span (i+m) j := by simp [span];ring
  have h₃ : i+m ≤ j := by
    rw [span] at ht
    exact_mod_cast (show (i:ℝ)+m ≤ j by linarith)
  have ht'' : (m:ℝ) ≤ span (i+m) j := by linarith
  obtain ⟨z,hz',hd₁,hd₂⟩ := round_step (a := v*m) (b := v*span (i+m) j)
    (by positivity) (mul_nonneg hv (hm'.le.trans ht'')) hx hy
    (by rw [← mul_add,← h₂];exact hd)
  have hp := h.short_connect a hz (Nat.le_add_right i m) (h₃.trans hj) (by omega)
    h₁.ge (by linarith) hx hz' hv hv' (by rw [h₁]; exact hd₁)
  have hq := h.interpolate a hz h₃ hj (by omega) ht'' hz' hy hv hv' hd₂
  refine (hp.append hq (by omega) h₃).mono ?_
  rw [h₁,h₂]
  linarith only [htoll]
termination_by j-i
decreasing_by omega

end
end KPZ.Barrier
