module

public import KPZ.Corner.Translate.Monotone

@[expose] public section

namespace KPZ.Corner

open MeasureTheory Filter Topology
open KPZDirectedLandscape KPZDirectedLandscape.FieldProbability
open ReferenceCompact
noncomputable section

variable {p x : ℕ → Cell} {a s y t : ℝ} {r u : ℤ}
  {κ : ℕ → ℕ} {Q : FieldLaw} {γ : ProbabilityMeasure Draw}

private structure OnScale (p : ℕ → Cell) (a s : ℝ) : Prop where
  space : Tendsto (fun n => (((p n).1:ℝ)-(p n).2)/(2*(n:ℝ)^2)) atTop (𝓝 a)
  time : Tendsto (fun n => (((p n).1:ℝ)+(p n).2)/(n:ℝ)^3) atTop (𝓝 s)

private theorem OnScale.ordered (hp : OnScale p a 0) (hx : OnScale x y t) (ht : 0 < t) :
    ∀ᶠ n in atTop, p n ≤ x n := by
  have h := (((hx.space.sub hp.space).const_mul 2).div_atTop tendsto_natCast_atTop_atTop).abs
  rw [abs_zero] at h
  have hh := hx.time.sub hp.time
  rw [sub_zero] at hh
  filter_upwards [h.eventually_lt hh ht,eventually_gt_atTop 0] with n hn hn'
  rw [abs_lt] at hn
  field_simp at hn
  have h₁ : ((p n).1:ℝ) ≤ (x n).1 := by linarith only [hn]
  have h₂ : ((p n).2:ℝ) ≤ (x n).2 := by linarith only [hn]
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem eventually_between (ht : 0 < t)
    (ha : Tendsto (fun n => (((p n).1:ℝ)-(p n).2)/(2*(n:ℝ)^2)) atTop (𝓝 a))
    (hs : Tendsto (fun n => (((p n).1:ℝ)+(p n).2)/(n:ℝ)^3) atTop (𝓝 0))
    (hy : Tendsto (fun n => (((x n).1:ℝ)-(x n).2)/(2*(n:ℝ)^2)) atTop (𝓝 y))
    (hd : Tendsto (fun n => (((x n).1:ℝ)+(x n).2)/(n:ℝ)^3) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, p n ≤ x n :=
  OnScale.ordered ⟨ha,hs⟩ ⟨hy,hd⟩ ht

/-- Rounding the layer number keeps the particle index fixed. -/
private def layer (r : ℤ) (p : Cell) := (p.1+p.2)/2+r

private def pad (r : ℤ) (p : Cell) : Cell := (2*layer r p-p.2,p.2)

private theorem offset (p : ℕ → Cell) (hr : 0 ≤ r ∧ r ≤ 1)
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => (((pad r (p n)).1:ℝ)-(p n).1)/f n) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hf)
  filter_upwards [hf.eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hn]
  refine div_le_div_of_nonneg_right ?_ hn.le
  exact_mod_cast (show |(pad r (p n)).1-(p n).1| ≤ 2 by
    simp only [pad,layer,abs_le]; omega)

private theorem OnScale.rounding (hp : OnScale p a s) (hr : 0 ≤ r ∧ r ≤ 1) :
    OnScale (fun n => pad r (p n)) a s := by
  constructor
  · have hi := hp.space.add (offset p hr
      (f := fun n => 2*(n:ℝ)^2) (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)))
    rw [add_zero] at hi
    exact hi.congr fun n => by simp only [pad]; ring
  · have hi := hp.time.add (offset p hr (f := fun n => (n:ℝ)^3)
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop))
    rw [add_zero] at hi
    exact hi.congr fun n => by simp only [pad]; ring

private def node (r u : ℤ) (p x : Cell) : Interpolation.Vertex :=
  (layer r p-p.2,layer r p,layer u x-x.2,layer u x)

private theorem grid_limit (hp : OnScale (fun n => pad r (p n)) a s)
    (hx : OnScale (fun n => pad u (x n)) y t) :
    Tendsto (fun n : ℕ => ReferenceCompact.grid n (node r u (p n) (x n))) atTop
      (𝓝 ((a,s,y,t) : Interpolation.Quad)) := by
  simp only [ReferenceCompact.grid,Interpolation.embed,node]
  refine (hp.space.congr ?_).prodMk_nhds
    ((hp.time.congr ?_).prodMk_nhds ((hx.space.congr ?_).prodMk_nhds (hx.time.congr ?_)))
  all_goals
    intro n
    simp only [pad]
    push_cast
    ring

private theorem padded_value {p x : Cell} (h : pad r p ≤ pad u x) (z : Reference.Environment) :
    between (pad r p) (pad u x) z -
      2*(((pad u x).1:ℝ)+(pad u x).2-(pad r p).1-(pad r p).2) =
      value (node r u p x) z + entry (layer r p) (layer r p-p.2) z := by
  have hh := h.1
  have hv := h.2
  simp only [pad] at hh hv
  have hs : (2*layer u x - 2*layer r p).toNat = span (layer r p) (layer u x) := by
    unfold span
    omega
  rw [between_eq h,add_sub_cancel_right]
  simp only [pad,node,value,arc,entry,sub_add_cancel,hs]
  rw [show layer r p-p.2+layer r p = 2*layer r p-p.2 by omega,
    show layer u x-x.2+layer u x = 2*layer u x-x.2 by omega,add_comm]

private theorem rounded_limit (h : Joint κ Q γ) (ht : 0 < t)
    (hp : OnScale p a 0) (hx : OnScale x y t) (hr : 0 ≤ r ∧ r ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) :
    ∀ᵐ w ∂(γ : Measure Draw), Tendsto (fun j =>
      (between (pad r (p (κ j))) (pad u (x (κ j))) (w.1 (κ j)) -
        2*(((x (κ j)).1:ℝ)+(x (κ j)).2-(p (κ j)).1-(p (κ j)).2))/(2*(κ j:ℝ)))
      atTop (𝓝 (fieldAt w.2 0 t ht a y)) := by
  have hp' := hp.rounding hr
  have hx' := hx.rounding hu
  have hg := grid_limit hp' hx'
  have he := (offset x hu tendsto_natCast_atTop_atTop).sub
    (offset p hr tendsto_natCast_atTop_atTop)
  filter_upwards [h.whole_limit (qx := ⟨(a,0,y,t),ht⟩)
    (v := fun n => node r u (p n) (x n)) hg] with w hw
  have hi := hw.add (he.comp h.diverges)
  rw [sub_zero,add_zero] at hi
  apply hi.congr'
  filter_upwards [h.diverges.eventually (hp'.ordered hx' ht)] with j hj
  unfold whole
  erw [← padded_value hj]
  simp only [Function.comp_def,pad]
  ring

private theorem pad_lo (p : Cell) : pad 0 p ≤ p := by
  exact ⟨by simp only [pad,layer]; omega,le_rfl⟩

private theorem pad_hi (p : Cell) : p ≤ pad 1 p := by
  exact ⟨by simp only [pad,layer]; omega,le_rfl⟩

theorem moving_between (h : Joint κ Q γ) (ht : 0 < t)
    (ha : Tendsto (fun n => (((p n).1:ℝ)-(p n).2)/(2*(n:ℝ)^2)) atTop (𝓝 a))
    (hs : Tendsto (fun n => (((p n).1:ℝ)+(p n).2)/(n:ℝ)^3) atTop (𝓝 0))
    (hy : Tendsto (fun n => (((x n).1:ℝ)-(x n).2)/(2*(n:ℝ)^2)) atTop (𝓝 y))
    (hd : Tendsto (fun n => (((x n).1:ℝ)+(x n).2)/(n:ℝ)^3) atTop (𝓝 t)) :
    ∀ᵐ w ∂(γ : Measure Draw), Tendsto (fun j =>
      (between (p (κ j)) (x (κ j)) (w.1 (κ j)) -
        2*(((x (κ j)).1:ℝ)+(x (κ j)).2-(p (κ j)).1-(p (κ j)).2))/(2*(κ j:ℝ)))
      atTop (𝓝 (fieldAt w.2 0 t ht a y)) := by
  have hn : ∀ᵐ w ∂(γ : Measure Draw), ∀ n i j, 0 ≤ w.1 n i j :=
    ae_all_iff.mpr fun n => (h.lattice n).quasiMeasurePreserving.ae nonnegative
  have hp : OnScale p a 0 := ⟨ha,hs⟩
  have hx : OnScale x y t := ⟨hy,hd⟩
  have h₀ : 0 ≤ (0:ℤ) ∧ (0:ℤ) ≤ 1 := by decide
  have h₁ : 0 ≤ (1:ℤ) ∧ (1:ℤ) ≤ 1 := by decide
  filter_upwards [hn,rounded_limit h ht hp hx h₁ h₀,rounded_limit h ht hp hx h₀ h₁]
    with w hw hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h.diverges.eventually ((hp.rounding h₁).ordered (hx.rounding h₀) ht)]
      with j hj
    exact div_le_div_of_nonneg_right
      (sub_le_sub (between_mono (hw _) (pad_hi _) hj (pad_lo _)) le_rfl) (by positivity)
  filter_upwards [h.diverges.eventually (hp.ordered hx ht)] with j hj
  exact div_le_div_of_nonneg_right
    (sub_le_sub (between_mono (hw _) (pad_lo _) hj (pad_hi _)) le_rfl) (by positivity)

end
end KPZ.Corner
