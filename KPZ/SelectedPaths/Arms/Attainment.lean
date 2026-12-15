module

public import KPZ.SelectedPaths.Arms.Signed

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}
  {d e : Wall g} {p : List Vertex}

def slope (g : Grid) (c : Setup) := g.speed * c.f.drift / c.f.layers

def Passable (g : Grid) (c : Setup) := |slope g c| ≤ 1

def rounded (g : Grid) (c : Setup) (t : ℤ) := ⌊slope g c * t⌋

theorem passable (hp : |pace c * g.speed| < (c.Λ:ℝ)^10) : Passable g c := by
  have he : slope g c = pace c * g.speed / (c.Λ:ℝ)^10 := by
    have := c.layers
    have := c.valid
    simp only [slope,pace,tick,tau,NNReal.coe_inv,NNReal.coe_pow,NNReal.coe_natCast]
    field_simp
  rw [Passable,he,abs_div,abs_of_pos (by have := c.valid; positivity : 0 < (c.Λ:ℝ)^10)]
  exact div_le_one_of_le₀ hp.le (by positivity)

theorem rounded_error (h : Through (rounded g c) v) :
    |slope g c * v.height - v.position| ≤ 2 := by
  have he (j : ℤ) : (rounded g c j:ℝ) ≤ slope g c*j ∧ slope g c*j < rounded g c j+1 :=
    ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  cases v with
  | site j x =>
    have hh := he j
    rw [Through] at h
    rw [h] at hh
    rw [Vertex.height,Vertex.position,abs_le]
    push_cast
    constructor <;> linarith only [hh]
  | mid j x =>
    have h₁ := he j
    have h₂ := he (j+1)
    rw [Vertex.height,Vertex.position,abs_le]
    rcases h with ⟨h,h'⟩|⟨h,h'⟩ <;>
      rw [h] at h₁ <;> rw [h'] at h₂ <;> push_cast at h₁ h₂ ⊢ <;>
      constructor <;> linarith only [h₁,h₂]

theorem rounded_band (hg : FrameAt g c) (h : Through (rounded g c) v) :
    Sharp.band g c 0 v := by
  have he : ordinate g c v = (1-g.s)*(slope g c*v.height-v.position)/(4*c.f.drift) := by
    have := c.layers
    have := c.drift
    rw [ordinate_eq,slope,time,space]
    field_simp
    ring
  have hh := (div_le_iff₀ g.s_pos).mp hg.fine
  have hd := c.scale.drift_real
  rw [Sharp.band,Int.cast_zero,zero_mul,sub_zero,he,abs_div,abs_mul,abs_of_pos g.remaining,
    abs_of_pos (by positivity : 0 < 4*(c.f.drift:ℝ)),div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (rounded_error h) g.remaining.le).trans
  linarith only [hh,g.s_pos]

private theorem sandwich {a b u v : ℝ} (hi₁ : 0 ≤ (i:ℝ)) (hi₂ : (i:ℝ) ≤ 1)
    (hl : |(1-g.s)*a - -4| ≤ g.s/50) (hr : |(1-g.s)*b - 4| ≤ g.s/50)
    (hu : |u-i| ≤ g.s/1000) (hv : |v-i| ≤ g.s/1000) :
    a ≤ u ∧ v ≤ b := by
  constructor
  · apply le_trans _ (le_sub_iff_add_le.mp (abs_le.mp hu).1)
    apply le_of_mul_le_mul_left _ g.remaining
    linarith only [abs_le.mp hl,mul_nonneg g.remaining.le hi₁,g.s_le,sq_nonneg g.s]
  apply le_trans (sub_le_iff_le_add.mp (abs_le.mp hv).2)
  apply le_of_mul_le_mul_left _ g.remaining
  linarith only [abs_le.mp hr,mul_le_mul_of_nonneg_left hi₂ g.remaining.le,
    g.s_pos,sq_nonneg g.s]

theorem Wall.meet (hg : FrameAt g c) (hp : Passable g c) (d : Wall g) (ω : Inputs)
    (hi : 0 ≤ i) (hi' : i ≤ 1) :
    ∃ v, Through (rounded g c) v ∧ d.Hit c i 0 ω v := by
  let X := rounded g c
  let Y := (d.road c i 0).site ω
  let n := 4*(c.f.layers:ℤ)
  have h₀ : 0 ≤ n := by unfold n; positivity
  have hi₁ : 0 ≤ (i:ℝ) := by exact_mod_cast hi
  have hi₂ : (i:ℝ) ≤ 1 := by exact_mod_cast hi'
  have he (t : ℤ) : |(1-g.s)*along c (Panels.pointAt X t) - t/(c.f.layers:ℝ)| ≤ g.s/50 := by
    have hh := rounded_band hg (show Through X (Panels.pointAt X t) from rfl)
    rw [Sharp.band,Int.cast_zero,zero_mul,sub_zero] at hh
    rw [along_eq,Panels.pointAt,time_site,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact hh
  have hh (t : ℤ) : |along c (Panels.pointAt Y t)-i| ≤ g.s/1000 :=
    Wall.Hit.along (show d.Hit c i 0 ω (Panels.pointAt Y t) from rfl) hg
  have ha : (n:ℝ)/(c.f.layers:ℝ) = 4 := by
    unfold n
    push_cast
    exact mul_div_cancel_right₀ _ (Nat.cast_pos.mpr c.layers).ne'
  have hl := he (-n)
  have hr := he n
  rw [Int.cast_neg,neg_div,ha] at hl
  rw [ha] at hr
  obtain ⟨hb,hc⟩ := sandwich hi₁ hi₂ hl hr (hh (-n)) (hh n)
  have hx : Panels.steps X := slope_floor_step hp
  have hy : Panels.steps Y := (d.road c i 0).steps ω
  obtain ⟨v,hv,hv',_⟩ := Panels.meet_through c ω hx hy (neg_le_self h₀)
    ((along_order c X Y _).mp hb) ((along_order c Y X _).mp hc)
  exact ⟨v,hv,hv'⟩

theorem exists_quote (hg : FrameAt g c) (hp : Passable g c) (d e : Wall g) (ω η : Inputs) :
    ∃ q u v p, Link c 0 0 d e ω η u v q p := by
  obtain ⟨u,hu,h₁⟩ := Wall.meet hg hp d ω (i := 0) le_rfl zero_le_one
  obtain ⟨v,hv,h₂⟩ := Wall.meet hg hp e η (i := 0+1) (by decide) (by decide)
  have ht : u.height ≤ v.height := by
    have h := h₁.time hg (rounded_band hg hu)
    have h' := h₂.time hg (rounded_band hg hv)
    rw [← time_le_iff c]
    simp only [levelTime,zero_add,Int.cast_zero,Int.cast_one] at h h'
    linarith only [abs_le.mp h,abs_le.mp h',g.s_le]
  obtain ⟨r,p,hw,_,h⟩ := hu.along hv c.Λ ω.1 (slope_floor_step hp) (before_after u).1 ht
  exact ⟨_,u,v,p,h₁,h₂,⟨_,hw,rfl⟩,fun w hw => rounded_band hg (h w hw)⟩

theorem minimum_mem (hg : FrameAt g c) (hp : Passable g c)
    (i k : ℤ) (d e : Wall g) (ω η : Inputs) :
    minimum c i k d e ω η ∈ quotes c i k d e ω η := by
  apply Set.Nonempty.csInf_mem _ (quotes_finite hg _ _ _ _ _ _)
  obtain ⟨q,u,v,p,h⟩ := exists_quote hg hp d e
    (Road.shift (place g c i k) ω) (Road.shift (place g c i k) η)
  have hl := h.shift hg
  rw [zero_add,zero_add] at hl
  exact ⟨_,_,_,_,hl⟩

theorem minimum_measurable (hg : FrameAt g c) (hp : Passable g c)
    {Ω : Type*} [MeasurableSpace Ω] {f f' : Ω → Inputs} (hf : Measurable f)
    (hf' : Measurable f') (i k : ℤ) (d e : Wall g) :
    Measurable (fun x => minimum c i k d e (f x) (f' x)) := by
  apply measurable_of_tendsto_metrizable' atTop
    (f := fun n : ℕ => fun x => clipped c i k d e n n (f x) (f' x))
    (fun n => measurable_clip hf hf' _ _ _ _ _ _ _)
  apply tendsto_pi_nhds.mpr
  intro x
  let a := minimum c i k d e (f x) (f' x)
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |a|)] with n hn
  rw [clip_eq hg ⟨_,minimum_mem hg hp _ _ _ _ _ _⟩ (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    min_eq_left (le_trans (le_abs_self _) hn),max_eq_right (abs_le.mp hn).1]

end
end KPZ.SelectedPaths.Arms
