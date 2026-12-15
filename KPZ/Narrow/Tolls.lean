module

public import KPZ.Narrow.Cumulative
public import KPZ.Lattice.Power

@[expose] public section

namespace KPZ.Narrow

open MeasureTheory Set Filter Penalty Road Local Junction KPZ.Lattice
open scoped Classical
noncomputable section

variable {x y z : Point} {f : Point → ℝ} {w : List Point}
  {c : Setup} {J P T : ℕ} {ω : Inputs} {K A : ℝ}

theorem truncate {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : t ≤ a + high a t := by
  unfold high
  split <;> linarith

theorem plan_sum (h : Plan J x y w) (hx : Cone 0 x) (hK : 0 ≤ K) :
    (w.map f).sum ≤ K*((y.1:ℝ)-x.1+1) +
      (cumulative (high K ∘ f) y - cumulative (high K ∘ f) x) + high K (f y) := by
  have hn : ∀ z, 0 ≤ (high K ∘ f) z := fun _ => high_nonneg hK _
  induction h with
  | stop x => simpa using truncate hK (f x)
  | @step x z y l h p ih =>
    have h₁ := cumulative_step hn hx h.ahead
    simp only [Function.comp_apply] at h₁
    have h₂ : (x.1:ℝ) + 1 ≤ z.1 := by exact_mod_cast (Int.add_one_le_of_lt h.ahead.2)
    rw [List.map_cons,List.sum_cons]
    linarith only [truncate hK (f x),h₁,ih (hx.trans h.ahead.1),
      mul_le_mul_of_nonneg_left h₂ hK,high_nonneg hK (f z)]

def toll (P : ℕ) := 4*joinBound P

theorem toll_pos (P : ℕ) : 0 < toll P := mul_pos (by norm_num) (joinBound_pos P)

def adjusted (c : Setup) (P : ℕ) (K : ℝ) (ω : Inputs) (x : Point) :=
  c.residual P x ω - toll P*cumulative (fun z => high K (c.light P z ω)) x

def Balanced (c : Setup) (ω : Inputs) :=
  ∀ a b q p, c.Follows ω a b q p → c.balance b ω - c.balance a ω ≤ q

theorem balanced (c : Setup) : ∀ᵐ ω ∂inputs c.Λ, Balanced c ω := c.balance_le

theorem paid (hb : Balanced c ω) (hK : 0 ≤ K) (hx : Cone 0 x) (hy : Cone x y)
    {q : ℝ} {p : List Vertex} (h : c.Follows ω (c.junction P x ω) (c.junction P y ω) q p) :
    adjusted c P K ω y - adjusted c P K ω x ≤ q := by
  have hh := cumulative_mono (f := fun z => high K (c.light P z ω))
    (fun _ => high_nonneg hK _) hx hy
  have hg : c.residual P y ω - c.residual P x ω ≤ q := hb _ _ _ _ h
  unfold adjusted
  linarith only [hg,mul_le_mul_of_nonneg_left hh (toll_pos P).le]

theorem slow_price (hb : Balanced c ω) (hs : Spacing J P) (hK : 0 ≤ K) (hx : Cone 0 x)
    (hy : Slow J x y) :
    adjusted c P K ω y - adjusted c P K ω x ≤ toll P*K*((y.1:ℝ)-x.1) := by
  obtain ⟨w,hw⟩ := hy.plan hs
  obtain ⟨q,p,hp,hq,_⟩ := c.connect_free hs hw ω
  have hg : c.residual P y ω - c.residual P x ω ≤ c.chargeList P w ω :=
    (hb _ _ _ _ hp).trans ((le_abs_self _).trans hq)
  let f := fun z => c.light P z ω
  have ha : (x.1:ℝ) + 1 ≤ y.1 := by
    have := hs.large
    have := hy.1
    exact_mod_cast (show x.1+1 ≤ y.1 by omega)
  have he : Ahead x y := ⟨hy.cone,by have := hs.large; have := hy.1; omega⟩
  have ht := cumulative_step (f := high K ∘ f) (fun _ => high_nonneg hK _) hx he
  have hl := plan_sum (f := f) hw hx hK
  have hu : (w.map f).sum ≤ 2*(K*((y.1:ℝ)-x.1) +
      (cumulative (high K ∘ f) y - cumulative (high K ∘ f) x)) := by
    linarith only [mul_le_mul_of_nonneg_left ha hK,hl,ht,
      (show 0 ≤ (high K ∘ f) x from high_nonneg hK _),
      (show (high K ∘ f) y = high K (f y) by rfl)]
  have hh := mul_le_mul_of_nonneg_left hu (by have := joinBound_pos P; positivity :
    0 ≤ 2*joinBound P)
  unfold f Function.comp at hh
  unfold Setup.chargeList at hg
  unfold adjusted toll
  linarith only [hg,hh]

theorem collect (hb : Balanced c ω) (hs : Spacing J P) (hK : 0 ≤ K) (hx : Cone 0 x)
    (h₁ : Slow J x (past T z)) (h₂ : Slow J (future T z) y)
    (ha : 0 < c.saving P T z ω) :
    adjusted c P K ω y - adjusted c P K ω x + c.saving P T z ω ≤
      toll P*K*((y.1:ℝ)-x.1) := by
  have h : Cone (past T z) (future T z) := by
    simp [Cone,past,future]
  have hy := hx.trans h₁.cone
  obtain ⟨p,hp,_⟩ := Setup.savingAt_positive ha
  have hg : adjusted c P K ω (future T z) - adjusted c P K ω (past T z) ≤
      -c.saving P T z ω := paid hb hK hy h hp
  have hd : ((past T z).1:ℝ) ≤ (future T z).1 := by exact_mod_cast h.time
  linarith only [slow_price hb hs hK hx h₁,hg,slow_price hb hs hK (hy.trans h) h₂,
    mul_le_mul_of_nonneg_left hd (mul_nonneg (toll_pos P).le hK)]

end
end KPZ.Narrow
