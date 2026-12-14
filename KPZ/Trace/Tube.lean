module

public import KPZ.Trace.Intervals

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Filter Set Penalty Road Junction Hull Panels
open scoped NNReal Classical
noncomputable section

variable {f : Filter ℕ} {C : ℕ → Setup} {X : ℕ → Inputs → ℤ → ℤ}
  {Z : ℕ → Point → Inputs → ℝ} {W : ℕ → ℝ} {D d T N K P : ℕ} {b M ε η U : ℝ}

def traced (C : ℕ → Setup) (X : ℕ → Inputs → ℤ → ℤ) (d : ℕ) (n N : ℕ) (ω : Inputs) :=
  Panels.trace (C n) (X n ω) N d

def PathBounds (f : Filter ℕ) (C : ℕ → Setup) (X : ℕ → Inputs → ℤ → ℤ) (d D : ℕ) :=
  ∀ η > (0:ℝ), ∀ᶠ n in f, ∀ᶠ N : ℕ in atTop, (inputs (C n).Λ).real
    {ω | ¬(Lattice.Tour 0 (D*N) (cells (C n) (X n ω) N d) ∧
      ∀ T, movement (C n) (X n ω) N T ≤ D*N)} ≤ η

def Confined (f : Filter ℕ) (C : ℕ → Setup) (X : ℕ → Inputs → ℤ → ℤ) (W : ℕ → ℝ) :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in f, 1 ≤ W n ∧
    ∀ ω t, |((tileAt (C n) (X n ω) t).2:ℝ)| ≤ B*W n

def PanelExcess (f : Filter ℕ) (C : ℕ → Setup) (X : ℕ → Inputs → ℤ → ℤ) (M : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ η > (0:ℝ), ∀ᶠ n in f, ∀ᶠ N : ℕ in atTop,
    (inputs (C n).Λ).real {ω | ε*N < totalExcess (C n) (X n ω) M N m} ≤ η

theorem Confined.start (h : Confined f C X W) (he : 0 < ε) :
    ∀ᶠ n in f, ∀ᶠ N : ℕ in atTop, ∀ ω, |(atRow (C n) (X n ω) 0:ℝ)| ≤ ε*N := by
  obtain ⟨B,_,hb⟩ := h
  filter_upwards [hb] with n hn
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop he
  filter_upwards [ht.eventually (eventually_ge_atTop (B*W n))] with N hN ω
  exact (hn.2 ω (layer (C n) 0)).trans hN

def tube (d N L : ℕ) : Finset Point :=
  Finset.Icc (-(d:ℤ)) ((N:ℤ)+d) ×ˢ Finset.Icc (-(L:ℤ)-d) ((L:ℤ)+d)

theorem cells_in_tube {c : Setup} {x : ℤ → ℤ} (d N : ℕ) {u : ℝ}
    (h : ∀ t, |((tileAt c x t).2:ℝ)| ≤ u) :
    cells c x N d ⊆ tube d N ⌈u⌉₊ := by
  intro y hy
  obtain ⟨a,ha,hd⟩ := mem_thick.mp hy
  have hr := segment_rows ha
  have hs : |a.2| ≤ (⌈u⌉₊:ℤ) := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
    exact_mod_cast (h t).trans (Nat.le_ceil u)
  simp only [tube,Finset.mem_product,Finset.mem_Icc]
  rw [distance_bounds,abs_le,abs_le] at hd
  rw [abs_le] at hs
  omega

theorem tube_card (d N L : ℕ) :
    (tube d N L).card = (N+2*d+1)*(2*L+2*d+1) := by
  simp only [tube,Finset.card_product,Int.card_Icc]
  congr 1 <;> omega

theorem tube_bound (d : ℕ) (hN : 0 < N) {B w : ℝ} (hb : 0 ≤ B) (hw : 1 ≤ w) :
    ((tube d N ⌈B*w⌉₊).card:ℝ) ≤ ((2*d+2)*(2*B+2*d+3))*w*N := by
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₂ : (⌈B*w⌉₊:ℝ) ≤ B*w+1 := (Nat.ceil_lt_add_one (by positivity)).le
  rw [tube_card]
  push_cast
  apply le_trans (b := ((2*d+2)*(N:ℝ))*((2*B+2*d+3)*w))
  · refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · nlinarith [Nat.cast_nonneg (α := ℝ) d]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  exact le_of_eq (by ring)

theorem Confined.in_tube (h : Confined f C X W) (hb : PathBounds f C X d D) :
    ∃ G, InTube f (fun n => inputs (C n).Λ) (traced C X d) D 1 G W := by
  obtain ⟨B,hB,hs⟩ := h
  refine ⟨(2*d+2)*(2*B+2*d+3),fun η hη => ?_⟩
  filter_upwards [hs,hb η hη] with n hn hb'
  filter_upwards [eventually_gt_atTop 0,hb'] with N hN he
  refine ⟨_,tube_bound d hN hB hn.1,(measureReal_mono ?_).trans he⟩
  intro ω hω hbad
  apply hω
  refine ⟨trace_valid hbad.1,?_⟩
  rw [traced,trace_eq]
  exact cells_in_tube d N (hn.2 ω)

end
end KPZ.Trace
