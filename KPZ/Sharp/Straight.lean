module

public import KPZ.Sharp.Diagonal
public import KPZ.Sharp.Flat
public import KPZ.Panels.Optimizer

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Panels Lower

def Straight (g : Grid) (d : Setup) (N : ℕ) (ω : Inputs) (X : ℤ → ℤ) (ε : ℝ) :=
  steps X ∧ X 0 = 0 ∧ payment d X N ω ≤ ε*N ∧ Flat g d X N (ε*N)

def Frequent (g : Grid) (d : Setup) (ε : ℝ) :=
  ∀ η > (0:ℝ), ∀ᶠ N : ℕ in atTop,
    (inputs d.Λ).real {ω | ¬ ∃ X, Straight g d N ω X ε} ≤ η

variable {g : Grid} {D m N : ℕ} {c d : Setup} {X : ℤ → ℤ} {ω : Inputs} {ε η : ℝ}

theorem Straight.mono (h : Straight g d N ω X ε) (he : ε ≤ η) :
    Straight g d N ω X η :=
  have hu := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) N)
  ⟨h.1,h.2.1,h.2.2.1.trans hu,h.2.2.2.mono hu⟩

theorem Frequent.mono (h : Frequent g d ε) (he : ε ≤ η) : Frequent g d η := by
  intro u hu
  filter_upwards [h _ hu] with N hN
  apply le_trans _ hN
  apply measureReal_mono _ (measure_ne_top _ _)
  exact fun ω hω ⟨X,hX⟩ => hω ⟨X,hX.mono he⟩

theorem payment_scale (hΛ : d.Λ = c.Λ) (hf : d.f = c.f.mul m) (N : ℕ) (X : ℤ → ℤ) (ω : Inputs) :
    payment d X N ω = payment c X (N*m) ω * (c.β/d.β) := by
  have := c.positive
  simp only [payment,hΛ,hf,Frame.mul,Nat.mul_assoc]
  field_simp

theorem Second.payment_eq (h : Second g D m c d) (N : ℕ) (X : ℤ → ℤ) (ω : Inputs) :
    payment d X N ω = payment c X (N*m) ω * (c.β/d.β) :=
  payment_scale h.mesh h.frame N X ω

theorem optimizer_ordinate (hf : d.f = c.f.mul m) (hg : FrameAt g d) (N : ℕ)
    (hv : |pace c*g.speed| < (c.Λ:ℝ)^10) (ω : Inputs) :
    ordinate g d (siteAt d (optimizer c g.speed (N*m) ω) N) =
      ordinate g d (siteAt d (optimizer c g.speed (N*m) ω) 0) := by
  obtain ⟨q,hq⟩ := hg.speed_int
  have he : ⌊g.speed*(↑(N*m):ℝ)*c.f.drift⌋ = (N:ℤ)*q := by
    have hx : g.speed*(↑(N*m):ℝ)*c.f.drift = ((↑N*q:ℤ):ℝ) := by
      simp only [Int.cast_mul,Int.cast_natCast,hq,hf,Frame.mul,Nat.cast_mul]
      ring
    rw [hx,Int.floor_intCast]
  rw [ordinate_eq,ordinate_eq,time_at,time_at,space_at,space_at,
    scale_layer hf,optimizer_end c hv,he,show Panels.layer d 0 = 0 by simp [Panels.layer],
    optimizer_start]
  have := d.drift
  simp only [Int.cast_mul,Int.cast_natCast,hq,Nat.cast_zero,Int.cast_zero]
  field_simp
  ring

theorem Second.end_position (h : Second g D m c d) (N : ℕ)
    (hv : |pace c*g.speed| < (c.Λ:ℝ)^10) (ω : Inputs) :
    ordinate g d (siteAt d (optimizer c g.speed (N*m) ω) N) =
      ordinate g d (siteAt d (optimizer c g.speed (N*m) ω) 0) :=
  optimizer_ordinate h.frame h.geometry N hv ω

theorem frequent_of_excess {A : ℝ} (hΛ : d.Λ = c.Λ) (hf : d.f = c.f.mul m)
    (hb : c.β ≤ A*d.β) (hg : FrameAt g d) (h₂ : 2 ≤ m)
    (hε : 0 < ε) (hu : ε ≤ 1) (hl : 1 ≤ ε*m)
    (hv : |pace c*g.speed| < (c.Λ:ℝ)^10) (hp : penalty c g.speed*m ≤ ε)
    (hc : Controlled g ε c m) : Frequent g d (max 14 (2*A)*ε) := by
  have hm' : 0 < m := by omega
  have ht : Tendsto (fun N : ℕ => N*m) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ => Nat.le_mul_of_pos_right _ hm') tendsto_id
  intro η hη
  filter_upwards [ht.eventually (optimizer_price c hv (show 0 < ε/m by positivity)
    (half_pos hη)),ht.eventually (hc.measure (half_pos hη))] with N hN hN'
  rw [hΛ]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hN hN').trans_eq (add_halves _)))
  intro ω hω
  by_contra hy
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_lt] at hy
  let X := optimizer c g.speed (N*m) ω
  have hx : steps X := optimizer_steps _ _ _ _
  have hx₀ : X 0 = 0 := optimizer_start _ _ _ _
  have hq : payment c X (N*m) ω ≤ 2*ε*N := by
    apply hy.1.trans
    rw [Nat.cast_mul,mul_comm (N:ℝ),← mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (Nat.cast_nonneg _)
  have he : Eligible c 0 1 (N*m) ω X := by
    refine ⟨hx,by simp [atRow,Panels.layer,hx₀],hq.trans ?_⟩
    rw [one_mul,Nat.cast_mul,mul_comm (N:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hu,
      (show (2:ℝ) ≤ m by exact_mod_cast h₂)]) (Nat.cast_nonneg _)
  apply hω
  refine ⟨X,hx,hx₀,?_,(flat_of_excess hf hm' (optimizer_ordinate hf hg N hv ω) (hy.2 X he) hl).mono ?_⟩
  · rw [payment_scale hΛ hf]
    apply (mul_le_mul hq ((div_le_iff₀ d.positive).mpr hb)
      (div_nonneg c.positive.le d.positive.le) (by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right (le_max_right (14:ℝ) (2*A))
      (mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) N))]
  gcongr
  exact le_max_left _ _

theorem Selected.frequent (h : Selected g D ε d) (hε : 0 < ε) (hu : ε ≤ 1) :
    Frequent g d (16*ε) := by
  obtain ⟨c,m,hm,h₂,hl,hv,hp,hc⟩ := h.chosen
  simpa only [show max 14 (2*(8:ℝ)) = 16 by norm_num] using
    frequent_of_excess hm.mesh hm.frame hm.budget hm.geometry h₂ hε hu hl hv hp hc

structure Rigid (g : Grid) (D : ℕ) (C : ℕ → Setup) : Prop where
  frame : ∀ n, FrameAt g (C n)
  price : ∀ n, NoSaving (C n) D
  flat : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, Frequent g (C n) ε

theorem rigid_exists (h : ¬ Improves g) (hD : 2 ≤ D) : ∃ C, Rigid g D C := by
  choose C hC using (fun i : ℕ =>
    selected_exists h hD (show (0:ℝ) < 1/(i+1) by positivity))
  refine ⟨C,fun i => ?_,fun i => ?_,?_⟩
  · obtain ⟨_,_,hm,_⟩ := (hC i).chosen
    exact hm.geometry
  · obtain ⟨_,_,hm,_⟩ := (hC i).chosen
    exact hm.expensive
  intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (16/ε))] with i hi
  apply ((hC i).frequent (by positivity)
    (by rw [one_div]; exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))).mono
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith only [(div_le_iff₀ hε).mp hi,hε]

end
end KPZ.Sharp
