module

public import KPZ.Profiles.Interpolation

@[expose] public section

namespace KPZ.FlatProfile

open Filter Topology Set Profiles Interpolation
noncomputable section

def grid (r : ℝ) (f : Line) : Line :=
  if r = 0 then f else
    ⟨fun x => line (x/r) fun i => f (i*r),
      continuous_line (f := fun i _ => f (i*r)) (by fun_prop) (fun _ => continuous_const)⟩

@[simp] theorem grid_zero (f : Line) : grid 0 f = f := ite_eq_left rfl

theorem grid_inv {w : ℝ} (hw : 0 < w) (f : Line) (y : ℝ) :
    grid w⁻¹ f y = line (w*y) (fun i => f (i/w)) := by
  simp only [grid,ite_eq_right (inv_ne_zero hw.ne'),ContinuousMap.coe_mk,inv_inv,
    mul_comm y,div_eq_mul_inv]

private def node (r y : ℝ) (e : ℤ) : ℝ :=
  if r = 0 then y else ((⌊y/r⌋ + e : ℤ) : ℝ)*r

private theorem node_close (r y : ℝ) {e : ℤ} (he : e = 0 ∨ e = 1) :
    |node r y e - y| ≤ |r| := by
  unfold node
  split
  · simp
  next hr =>
    have hc : Corner (y/r) (⌊y/r⌋+e) := by rcases he with rfl|rfl <;> simp [Corner]
    have h := mul_le_mul_of_nonneg_right hc.close (abs_nonneg r)
    rwa [← abs_mul,sub_mul,div_mul_cancel₀ _ hr,one_mul] at h

private abbrev Args := (ℝ × Line) × ℝ

private theorem node_limit (p : Args) (hp : p.1.1 = 0) {e : ℤ} (he : e = 0 ∨ e = 1) :
    Tendsto (fun q : Args => q.1.2 (node q.1.1 q.2 e)) (𝓝 p) (𝓝 (p.1.2 p.2)) := by
  apply Tendsto.eval (continuous_fst.snd.tendsto _)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (continuous_fst.fst.abs.add (continuous_snd.sub continuous_const).abs :
    Continuous fun q : Args => |q.1.1| + |q.2 - p.2|).tendsto p
  simp only [Pi.add_apply,hp,sub_self,abs_zero,add_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) h
  rw [Real.dist_eq]
  exact (abs_sub_le _ q.2 _).trans (add_le_add_left (node_close _ _ he) _)

theorem blend (a b t u : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (ha : a ≤ u) (hb : b ≤ u) :
    (1-t)*a+t*b ≤ u :=
  (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left hb ht)).trans_eq (by ring)

private theorem blend_lower (a b t u : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : u ≤ a) (hb : u ≤ b) : u ≤ (1-t)*a+t*b :=
  (le_of_eq (by ring)).trans (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left hb ht))

private theorem grid_value (r y : ℝ) (f : Line) :
    grid r f y = (1-Int.fract (y/r))*f (node r y 0) + Int.fract (y/r)*f (node r y 1) := by
  by_cases hr : r = 0
  · simp [hr,node]
  simp [grid,node,hr,line]

private theorem at_zero (p : Args) (hp : p.1.1 = 0) :
    ContinuousAt (fun q : Args => grid q.1.1 q.1.2 q.2) p := by
  have h₀ := node_limit p hp (Or.inl rfl)
  have h₁ := node_limit p hp (Or.inr rfl)
  have hl := h₀.min h₁
  have hu := h₀.max h₁
  rw [min_self] at hl
  rw [max_self] at hu
  rw [ContinuousAt]
  simp only [hp,grid_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun q => ?_) (fun q => ?_)
  · rw [grid_value]
    exact blend_lower _ _ _ _ (Int.fract_nonneg _) (Int.fract_lt_one _).le
      (min_le_left _ _) (min_le_right _ _)
  · rw [grid_value]
    exact blend _ _ _ _ (Int.fract_nonneg _) (Int.fract_lt_one _).le
      (le_max_left _ _) (le_max_right _ _)

private theorem away (p : Args) (hp : p.1.1 ≠ 0) :
    ContinuousAt (fun q : Args => grid q.1.1 q.1.2 q.2) p := by
  let z : Args → ℝ := fun q => q.2/q.1.1
  let g (i : ℤ) : Args → ℝ := fun q => q.1.2 (i*q.1.1)
  have hz : ContinuousAt z p := continuous_snd.continuousAt.div continuous_fst.fst.continuousAt hp
  have hg (i : ℤ) : ContinuousAt (g i) p :=
    continuous_fst.snd.continuousAt.eval (continuous_const.mul continuous_fst.fst).continuousAt
  let i := ⌊z p⌋
  have h : (i:ℝ)-1 < z p := by unfold i; linarith [Int.floor_le (z p)]
  have h' : z p < (i:ℝ)+1 := Int.lt_floor_add_one _
  have hc : ContinuousAt (fun q => g i q + max (z q-i) 0 * (g (i+1) q-g i q) +
      max ((i:ℝ)-z q) 0 * (g (i-1) q-g i q)) p := by fun_prop
  apply hc.congr
  filter_upwards [hz (Ioo_mem_nhds h h'),
    (continuous_fst.fst.continuousAt (x := p)).eventually_ne hp] with q hq hr
  simp only [grid,ite_eq_right hr,ContinuousMap.coe_mk]
  exact (local_line hq.1 hq.2 (fun j => g j q)).symm

@[fun_prop] theorem continuous_grid : Continuous (fun p : ℝ × Line => grid p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.1.1 = 0
  · exact at_zero p hp
  exact away p hp

end

end KPZ.FlatProfile
