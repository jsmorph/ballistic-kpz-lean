module

public import KPZ.Sharp.Omission

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower

def nudge (g : Grid) (c : Setup) (a : ℤ) := ⌊2*a*g.σ*c.f.space⌋

def move (g : Grid) (c : Setup) (a : ℤ) : Point := (0,nudge g c a)

def moved (g : Grid) (c : Setup) (a : ℤ) (X : ℤ → ℤ) (t : ℤ) := X t - nudge g c a

variable {g : Grid} {c : Setup} {X : ℤ → ℤ} {N i j : ℕ} {v : Vertex} {a : ℤ} {E : ℝ}

theorem time_shift (c : Setup) (p : Point) (v : Vertex) :
    time c (v.shift p) = time c v + p.1/(c.f.layers:ℝ) := by
  rw [time,time,Vertex.shift_height]
  push_cast
  have := c.layers
  field_simp

theorem space_shift (c : Setup) (p : Point) (v : Vertex) :
    space c (v.shift p) = space c v + p.2/(c.f.drift:ℝ) := by
  rw [space,space,Vertex.shift_position]
  push_cast
  have := c.drift
  field_simp

theorem moved_here (hv : Here c (moved g c a X) i j v) :
    Here c X i j (v.shift (move g c a)) := by
  obtain ⟨hh,hl,hu⟩ := hv
  rw [Here,Vertex.shift_height,move]
  simp only [mul_zero,add_zero]
  refine ⟨?_,hl,hu⟩
  cases v <;> simp only [Through,Vertex.shift,moved,add_zero] at hh ⊢ <;> omega

theorem FrameAt.nudge_eq (h : FrameAt g c) (a : ℤ) :
    (nudge g c a:ℝ) = 2*a*g.σ*c.f.space := by
  obtain ⟨k,hk⟩ := h.shift_int
  have he : 2*a*g.σ*c.f.space = ((2*a*k:ℤ):ℝ) := by
    rw [← hk]
    push_cast
    linarith only [congrArg (fun x : ℝ => 2*a*k*x) g.σ_mul]
  rw [nudge,he,Int.floor_intCast]

theorem FrameAt.move_ordinate (h : FrameAt g c) (a : ℤ) (v : Vertex) :
    ordinate g c (v.shift (move g c a)) = ordinate g c v - a*g.σ := by
  have he : (1-g.s)*nudge g c a = 2*a*g.σ*c.f.drift := by
    rw [h.nudge_eq,h.space]; ring
  rw [ordinate_eq,ordinate_eq,time_shift,space_shift,move]
  have := c.drift
  simp only [Int.cast_zero,zero_div,add_zero]
  field_simp
  linarith only [he]

theorem Flat.move (h : Flat g c X N E) (hg : FrameAt g c) (a : ℤ) :
    Flat g c (moved g c a X) N E := by
  obtain ⟨F,hm,h₀,h₁,hF⟩ := h
  refine ⟨F,hm,h₀,h₁,?_⟩
  intro i j hi hj v w hv hw
  have h := hF _ _ hi hj _ _ (moved_here hv) (moved_here hw)
  rwa [hg.move_ordinate,hg.move_ordinate,sub_sub_sub_cancel_right] at h

theorem moved_steps (h : steps X) (g : Grid) (c : Setup) (a : ℤ) :
    steps (moved g c a X) := by
  intro i
  rw [moved,moved,sub_sub_sub_cancel_right]
  exact h i

theorem payment_moved (g : Grid) (c : Setup) (a : ℤ) (X : ℤ → ℤ) (N : ℕ) (ω : Inputs) :
    payment c (moved g c a X) N (Road.shift (move g c a) ω) = payment c X N ω := by
  unfold payment Road.travel
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Road.shift,stepCost_translate,moved,move,add_zero,sub_add_cancel]

theorem moved_start (h : FrameAt g c) (a : Fin g.rows) (hx : X 0 = 0) :
    |space c (siteAt c (moved g c a X) 0)| ≤ 4 := by
  have he : (a.val:ℝ)*g.σ ≤ 1 := by
    rw [mul_comm,← g.σ_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a.isLt.le) g.σ_pos.le
  rw [space_at,moved,show Panels.layer c 0 = 0 by simp [Panels.layer],hx,zero_sub,
    Int.cast_neg,h.nudge_eq,Int.cast_natCast]
  have hp : 0 < c.f.space := pos_of_mul_pos_left
    (h.space ▸ c.scale.drift_real : 0 < c.f.space*(1-g.s)) g.remaining.le
  rw [abs_div,abs_neg,abs_of_nonneg (by have := g.σ_pos; positivity),
    abs_of_pos c.scale.drift_real,div_le_iff₀ c.scale.drift_real,h.space]
  linarith only [mul_le_mul_of_nonneg_right he hp.le,mul_le_mul_of_nonneg_right g.s_le hp.le,hp]

theorem all_shifts {Λ : ℕ} {ι : Type*} [Fintype ι] {P : ℕ → Inputs → Prop}
    (hp : OnEvents (inputs Λ) P) (p : ι → Point) :
    OnEvents (inputs Λ) (fun N ω => ∀ a, P N (Road.shift (p a) ω)) := by
  obtain ⟨A,hA,h₁,h₂⟩ := hp
  refine ⟨fun N => ⋂ a, Road.shift (p a) ⁻¹' A N,fun N => MeasurableSet.iInter
    (fun a => (shift_law Λ (p a)).measurable (hA N)),?_,?_⟩
  · have he : ∀ᵐ ω ∂inputs Λ, ∀ a, ∀ᶠ n in atTop, Road.shift (p a) ω ∈ A n :=
      ae_all_iff.mpr (fun a => (shift_law Λ (p a)).quasiMeasurePreserving.ae h₁)
    filter_upwards [he] with ω hω
    filter_upwards [eventually_all.mpr hω] with n hn using Set.mem_iInter.mpr hn
  exact fun N ω hω a => h₂ N _ (Set.mem_iInter.mp hω a)

def Safe (g : Grid) (c : Setup) (P : ℕ) (N : ℕ) (ω : Inputs) (X : ℤ → ℤ)
    (α ε : ℝ) :=
  ∀ a : Fin g.rows, Omissions c P 2 N (Road.shift (move g c a) ω) (moved g c a X) α ε

theorem safe_paths {C : ℕ → Setup} {J P : ℕ} {ε : ℝ}
    (hs : Spacing J P) (h : ∀ n, FrameAt g (C n)) (hε : 0 < ε) (U : Ultrafilter ℕ) :
    ∃ δ α : ℝ, 0 < δ ∧ 0 < α ∧ ∀ᶠ n in (U:Filter ℕ), OnEvents (inputs (C n).Λ)
      (fun N ω => ∀ X, Straight g (C n) N ω X δ → Safe g (C n) P N ω X α ε) := by
  obtain ⟨δ,α,hd,ha,hu⟩ := omit_flat g hs (by decide : 0 < 2) C U hε
  refine ⟨δ,α,hd,ha,?_⟩
  filter_upwards [hu] with n hn
  apply (all_shifts hn (fun a : Fin g.rows => move g (C n) a)).mono
  intro N ω hω X hx a
  exact hω a _ (moved_steps hx.1 _ _ _) (moved_start (h n) a hx.2.1)
    (hx.2.2.2.move (h n) _)

end
end KPZ.Sharp
