module

public import KPZ.SelectedPaths.Witness
public import KPZ.Sharp.Diagonal
public import KPZ.Hull.Subsequence

@[expose] public section

namespace KPZ.SelectedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω : Inputs} {u M a ε δ H p K : ℝ}
  {U : Ultrafilter ℕ} {C : ℕ → Setup}

variable {g : Sharp.Grid} {B E : ℝ} {W : Inputs → ℝ}

def event (g : Sharp.Grid) (c : Setup) (B E : ℝ) (W : Inputs → ℝ) : Set Inputs :=
  {ω | ∃ a b r w, Walk c.Λ ω.1 a b r w ∧
    (∀ v ∈ a::w, |(1+g.s)*time c v| ≤ B ∧ |(1-g.s)*space c v| ≤ B) ∧
    defect c.Λ a b r ω.1 ≤ W ω ∧
    ∃ x ∈ a::w, ∃ y ∈ a::w, x.height < y.height ∧
      E ≤ |(1-g.s)*(space c y-space c x)| - (1+g.s)*(time c y-time c x)}

theorem event_subset (he : 0 ≤ E) :
    event g c B E W ⊆ Witness c (2*B) g.speed E W := by
  rintro ω ⟨a,b,r,w,hw,hs,hq,x,hx,y,hy,ht,hv⟩
  refine ⟨a,b,r,w,hw,?_,hq,x,hx,y,hy,ht,?_⟩
  · intro v h
    obtain ⟨h₁,h₂⟩ := hs v h
    rw [abs_mul,abs_of_pos (by have := g.s_pos; positivity : (0:ℝ)<1+g.s)] at h₁
    rw [abs_mul,abs_of_pos g.remaining] at h₂
    constructor
    · linarith only [h₁,mul_nonneg g.s_pos.le (abs_nonneg (time c v)),abs_nonneg (time c v)]
    linarith only [h₂,mul_le_mul_of_nonneg_right g.s_le (abs_nonneg (space c v)),
      abs_nonneg (space c v)]
  rw [abs_mul,abs_of_pos g.remaining] at hv
  apply le_of_mul_le_mul_left _ g.remaining
  have h : (1-g.s)*g.speed = 1+g.s := mul_div_cancel₀ _ g.remaining.ne'
  rw [mul_sub,← mul_assoc,h]
  linarith only [hv,mul_nonneg g.s_pos.le he]

def Uniform (g : Sharp.Grid) (c : Setup) (m : ℕ) (H R ε p : ℝ) : Prop :=
  ∀ W : Inputs → ℝ, Integrable W (inputs c.Λ) → (∀ᵐ ω ∂inputs c.Λ, 0 ≤ W ω) →
    (∫ ω, W ω ∂inputs c.Λ) ≤ H*m*c.β →
    (inputs c.Λ).real (event g c (R*m) (ε*m) W) ≤ p

theorem Uniform.mono {R H' R' ε' p' : ℝ} (h : Uniform g c m H R ε p)
    (hh : H' ≤ H) (hr : R' ≤ R) (he : ε ≤ ε') (hp : p ≤ p') :
    Uniform g c m H' R' ε' p' := by
  intro W hi hw hx
  have hm := Nat.cast_nonneg (α := ℝ) m
  apply le_trans _ ((h W hi hw (hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh hm) c.positive.le))).trans hp)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨a,b,r,w,hw,hs,hq,x,hx,y,hy,ht,hv⟩
  have hr' := mul_le_mul_of_nonneg_right hr hm
  exact ⟨a,b,r,w,hw,fun v h => ⟨(hs v h).1.trans hr',(hs v h).2.trans hr'⟩,
    hq,x,hx,y,hy,ht,(mul_le_mul_of_nonneg_right he hm).trans hv⟩

theorem fast_witness (hs : Spacing J P)
    (hm : ∀ x ∈ attainable (U:Filter ℕ) C P, |x.1| ≤ g.speed)
    (hH : 0 < H) (he : 0 < ε) (hp : 0 < p) (R : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), Uniform g (C n) m H R ε p := by
  filter_upwards [witness_bound hs hm g.speed_le hH he hp (2*R)] with m hm
  filter_upwards [hm] with n hn W hi hw hx
  rw [mul_assoc (2:ℝ) R] at hn
  apply le_trans _ (hn W hi hw hx)
  exact measureReal_mono (event_subset (by positivity)) (measure_ne_top _ _)

structure Estimates (g : Sharp.Grid) (C : ℕ → Setup) : Prop where
  witness : ∀ H R ε p : ℝ, 0 < H → 0 < ε → 0 < p →
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Uniform g (C n) m H R ε p
  excess : ∀ ε > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    Sharp.Controlled g ε (C n) m

theorem subsequence (hU : (U:Filter ℕ) ≤ atTop) (hs : Spacing J P)
    (hm : ∀ x ∈ attainable (U:Filter ℕ) C P, |x.1| ≤ g.speed) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Estimates g (C ∘ φ) := by
  let Q (k m n : ℕ) := Uniform g (C n) m (k+1) (k+1) (1/(k+1)) (1/(k+1)) ∧
    Sharp.Controlled g (1/(k+1)) (C n) m
  have he (k : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), Q k m n := by
    have hk : 0 < 1/((k:ℝ)+1) := by positivity
    filter_upwards [fast_witness hs hm (by positivity : 0 < (k:ℝ)+1) hk hk (k+1),
      Panels.excess_events hs g.speed_pos.le hm (fun _ => 0) 1 hk] with m h₁ h₂
    exact h₁.and h₂
  choose a ha using fun k => eventually_atTop.mp (he k)
  obtain ⟨φ,hφ,hφ'⟩ := Hull.subsequence hU
    (P := fun j : ℕ × ℕ => fun n => a j.1 ≤ j.2 → Q j.1 j.2 n) (by
      intro j
      by_cases hj : a j.1 ≤ j.2
      · exact (ha _ _ hj).mono fun _ h _ => h
      exact Eventually.of_forall fun _ h => (hj h).elim)
  have hq (k : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Q k m (φ n) := by
    filter_upwards [eventually_ge_atTop (a k)] with m hm
    exact (hφ' (k,m)).mono fun _ h => h hm
  have hk {t : ℝ} (ht : 0 < t) : ∀ᶠ k : ℕ in atTop, 1/((k:ℝ)+1) ≤ t := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1/t))] with k h
    rw [div_le_iff₀' (by positivity)]
    linarith only [(div_le_iff₀ ht).mp h,ht]
  refine ⟨φ,hφ,?_,?_⟩
  · intro H R ε p _ he hp
    obtain ⟨k,hε,hp',hr⟩ := ((hk he).and ((hk hp).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (max H R))))).exists
    rw [max_le_iff] at hr
    filter_upwards [hq k] with m hm
    filter_upwards [hm] with n hn
    exact hn.1.mono (by linarith) (by linarith) hε hp'
  intro ε he
  obtain ⟨k,hk⟩ := (hk he).exists
  filter_upwards [hq k] with m hm
  filter_upwards [hm] with n hn
  exact Panels.OnEvents.mono hn.2 (fun N _ h X hx =>
    (h X hx).trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg N)))

end
end KPZ.SelectedPaths
