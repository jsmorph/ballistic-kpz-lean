module

public import KPZ.ReferenceCompact.Whole

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open ReferenceCompact
noncomputable section

/-- Last passage to jump `m+1` of particle `k+1`, including the starting weight. -/
def passage (m k : ℕ) (z : Reference.Environment) : ℝ :=
  z (-1) 0 + Reference.point z 0 (m+k) m + 2*((m:ℝ)+k)

@[fun_prop] theorem continuous_passage (m k : ℕ) : Continuous (passage m k) := by
  unfold passage
  fun_prop

theorem passage_mono {z : Reference.Environment} {m k M K : ℕ}
    (hz : ∀ i j, 0 ≤ z i j) (hm : m ≤ M) (hk : k ≤ K) :
    passage m k z ≤ passage M K z := by
  let d := M+K-(m+k)
  have he : m+k+d = M+K := by unfold d; omega
  have h₁ : (m:ℤ) ≤ M := by omega
  have h₂ : (M:ℤ) ≤ m+d := by omega
  have hs := ReferenceSpatial.point_split_lower (i := 0) (s := m+k) z
    (by omega) (by omega) h₁ h₂
  have hp := point_min (z := ReferenceSpatial.delay (m+k) z) (fun i j => hz _ _) h₁ h₂
  rw [he] at hs
  have hr : (m:ℝ)+k+d = M+K := by exact_mod_cast he
  unfold passage
  linarith only [hr,hs,hp]

private def vertex (a b : ℕ) : Interpolation.Vertex := (0,0,(a:ℤ)-b,(a:ℤ)+b)

private theorem centered (a b : ℕ) (z : Reference.Environment) :
    passage (2*a) (2*b) z - 2*(((2*a:ℕ):ℝ)+(2*b:ℕ)) =
      value (vertex a b) z + entry 0 0 z := by
  have ha : advance 0 z = z := by funext i; simp [advance]
  have ht : span 0 ((a:ℤ)+b) = 2*a+2*b := by unfold span; omega
  have hj : (a:ℤ)-b+(a+b) = ↑(2*a:ℕ) := by omega
  simp only [passage,vertex,value,arc,entry,ht,mul_zero,ha,zero_add,hj,zero_sub,
    add_sub_cancel_right]
  exact add_comm _ _

private theorem perturb {u v w : ℕ → ℝ} {x : ℝ}
    (h : Tendsto (fun n => u n / w n) atTop (𝓝 x))
    (hw : Tendsto w atTop atTop) (he : ∀ n, |v n - u n| ≤ 8) :
    Tendsto (fun n => v n / w n) atTop (𝓝 x) := by
  have h₀ : Tendsto (fun n => (v n-u n)/w n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := (8:ℝ))).div_atTop hw)
    filter_upwards [hw.eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (he n) hn.le
  simpa only [sub_div,sub_add_cancel,zero_add] using h₀.add h

variable {κ m k : ℕ → ℕ} {Q : FieldLaw} {γ : ProbabilityMeasure Draw} {y t : ℝ}

private theorem rounded (h : Joint κ Q γ) (ht : 0 < t)
    (hy : Tendsto (fun n => ((m n:ℝ)-k n)/(2*(n:ℝ)^2)) atTop (𝓝 y))
    (hd : Tendsto (fun n => ((m n:ℝ)+k n)/(n:ℝ)^3) atTop (𝓝 t))
    (a b : ℕ → ℕ) (ha : ∀ n, |2*(a n:ℝ)-m n| ≤ 2) (hb : ∀ n, |2*(b n:ℝ)-k n| ≤ 2) :
    ∀ᵐ w ∂(γ : Measure Draw), Tendsto
      (fun j => (passage (2*a (κ j)) (2*b (κ j)) (w.1 (κ j)) -
        2*((m (κ j):ℝ)+k (κ j)))/(2*(κ j:ℝ)))
      atTop (𝓝 (fieldAt w.2 0 t ht 0 y)) := by
  have h₁ : Tendsto (fun n => 2*((a n:ℝ)-b n)/(2*(n:ℝ)^2)) atTop (𝓝 y) := by
    refine perturb hy (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)) fun n => ?_
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (ha n),abs_le.mp (hb n)]
  have h₂ : Tendsto (fun n => 2*((a n:ℝ)+b n)/(n:ℝ)^3) atTop (𝓝 t) := by
    refine perturb hd ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
      tendsto_natCast_atTop_atTop) fun n => ?_
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (ha n),abs_le.mp (hb n)]
  have hv : Tendsto (fun n : ℕ => ReferenceCompact.grid n (vertex (a n) (b n))) atTop
      (𝓝 ((0,0,y,t) : Interpolation.Quad)) := by
    simp only [ReferenceCompact.grid,Interpolation.embed,vertex,Int.cast_zero,zero_div,Int.cast_sub,
      Int.cast_add,Int.cast_natCast]
    refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      ((h₁.congr' ?_).prodMk_nhds (h₂.congr' ?_)))
    · filter_upwards with n
      rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    · filter_upwards with n
      rw [div_div_eq_mul_div, mul_comm (2:ℝ)]
  filter_upwards [h.whole_limit (qx := ⟨(0,0,y,t),ht⟩)
    (v := fun n => vertex (a n) (b n)) hv] with w hw
  unfold whole at hw
  refine perturb hw ((tendsto_natCast_atTop_atTop.comp h.diverges).const_mul_atTop
    (by norm_num)) fun j => ?_
  erw [← centered]
  push_cast
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (ha (κ j)),abs_le.mp (hb (κ j))]

private theorem half (m r : ℕ) (hr : r ≤ 1) : |2*((m/2+r:ℕ):ℝ)-m| ≤ 2 := by
  have h₁ : (m:ℝ) ≤ 2*((m/2+r:ℕ):ℝ)+2 := by
    exact_mod_cast (show m ≤ 2*(m/2+r)+2 by omega)
  have h₂ : 2*((m/2+r:ℕ):ℝ) ≤ m+2 := by
    exact_mod_cast (show 2*(m/2+r) ≤ m+2 by omega)
  rw [abs_le]
  constructor <;> linarith

theorem moving (h : Joint κ Q γ) (ht : 0 < t)
    (hy : Tendsto (fun n => ((m n:ℝ)-k n)/(2*(n:ℝ)^2)) atTop (𝓝 y))
    (hd : Tendsto (fun n => ((m n:ℝ)+k n)/(n:ℝ)^3) atTop (𝓝 t)) :
    ∀ᵐ w ∂(γ : Measure Draw), Tendsto
      (fun j => (passage (m (κ j)) (k (κ j)) (w.1 (κ j)) -
        2*((m (κ j):ℝ)+k (κ j)))/(2*(κ j:ℝ)))
      atTop (𝓝 (fieldAt w.2 0 t ht 0 y)) := by
  have hn : ∀ᵐ w ∂(γ : Measure Draw), ∀ n i j, 0 ≤ w.1 n i j :=
    ae_all_iff.mpr fun n => (h.lattice n).quasiMeasurePreserving.ae nonnegative
  have hc (r : ℕ) (hr : r ≤ 1) := rounded h ht hy hd (fun n => m n/2+r)
    (fun n => k n/2+r) (fun n => half _ _ hr) (fun n => half _ _ hr)
  filter_upwards [hn,hc 0 (by decide),hc 1 le_rfl] with w hw hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun j => ?_) (fun j => ?_)
  all_goals
    refine div_le_div_of_nonneg_right (sub_le_sub
      (passage_mono (hw _) ?_ ?_) le_rfl) (by positivity) <;> omega

end
end KPZ.Corner
