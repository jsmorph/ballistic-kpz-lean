module

public import KPZ.Slow.Total

@[expose] public section

namespace KPZ.SlowIntervals

open MeasureTheory Set Filter Penalty Road Local Junction Tests Activation Trials Access
open scoped Classical
noncomputable section

variable {c : Setup} {J P T B t R r Q m N i : ℕ} {z x : Point} {ω : Inputs}
  {k : ℤ} {H p A v u L ε : ℝ} {Z : Finset Point} {S : Set Point} {G D : Inputs → ℝ}
variable {Y : Inputs → ℤ → ℤ} {start₀ a j d : ℕ} {F : ℕ → ℝ} {b δ : ℝ}

variable {W : ∀ j, Window c Y T B t R m (a+j*m) L}

variable {η : ℝ} {z₀ : ℕ}

def HasWindows (c : Setup) (Y : Inputs → ℤ → ℤ) (T B t R : ℕ) (L : ℝ) :=
  ∃ a m : ℕ, 0 < m ∧ ∀ j, Nonempty (Window c Y T B t R m (a+j*m) L)

def Misses (c : Setup) (P T B t R r Q : ℕ) (v u H : ℝ) (d : ℕ) (ε : ℝ) :=
  Panels.OnEvents (inputs c.Λ) (fun N ω => ∀ X, (Panels.atRow c X 0).natAbs ≤ N →
    Panels.variation c X N ≤ d*N →
    T*∑ i ∈ Finset.range (N/T), ind (missed c P T B t R r Q v u H (place c X T B i)) ω ≤ ε*N)

def Regulated (c : Setup) (P z₀ d : ℕ) :=
  Panels.OnEvents (inputs c.Λ) (fun N ω => ∀ X, Panels.Eligible c z₀ 1 N ω X →
    Panels.variation c X N ≤ d*N ∧ Panels.DebitBound c P ω X N (d*N))

theorem Parameters.probability (h : Parameters J P T B t R r Q b v H u A)
    (hW : HasWindows c Y T B t R L) (hε : 0 < ε) (hη : 0 < η)
    (he : rate R Q L r ≤ ε*η/32) (hd : 2*d ≤ A*(ε/4))
    (hy : ∀ᶠ N : ℕ in atTop, (inputs c.Λ).real {ω | ¬ Panels.Eligible c z₀ 1 N ω (Y ω)} ≤ η/4)
    (hr : Regulated c P z₀ d) (hv : Misses c P T B t R r Q v u H d (ε/4)) :
    ∀ᶠ N : ℕ in atTop, (inputs c.Λ).real
      {ω | ε*N < (↑(Trace.slow c (Y ω) b N T).card:ℝ)*T} ≤ η := by
  obtain ⟨a,m,hm,hw⟩ := hW
  let W := fun j => Classical.choice (hw j)
  have h₀ := (Panels.OnEvents.and hr hv).measure (show 0 < η/2 by positivity)
  have h₁ := tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < ε/4 by positivity)
  filter_upwards [hy,h₀,eventually_ge_atTop z₀,eventually_ge_atTop (m*T),eventually_gt_atTop 0,
    h₁.eventually (eventually_ge_atTop ((a:ℝ)*T))] with N hN hN' hz hm' hn ha
  have h₂ := h.total_rare W hm' hn hε hη he
  have h₃ := h.upper W hm hd (N := N) ha
  have hp := (measureReal_union_le _ _).trans
    (add_le_add hN ((measureReal_union_le _ _).trans (add_le_add hN' h₂)))
  apply le_trans _ (hp.trans_eq (by ring))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h₃] with ω hω
  intro hbad
  by_cases hgood : Panels.Eligible c z₀ 1 N ω (Y ω)
  · refine Or.inr (or_iff_not_imp_left.mpr ?_)
    intro hh
    have hboth := not_not.mp hh
    have hx := hboth.1 _ hgood
    rw [mem_ofPred_eq]
    apply le_of_not_gt
    intro hb
    exact not_lt.mpr (hω hgood.1 hx.2 (hboth.2 _ (hgood.2.1.trans hz) hx.1) hb.le) hbad
  exact Or.inl hgood

end
end KPZ.SlowIntervals
