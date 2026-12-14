module

public import KPZ.Access.Costs
public import KPZ.Panels.Contacts

@[expose] public section

namespace KPZ.Access

open MeasureTheory Set Penalty Road Local Junction Filter
open scoped Classical
noncomputable section

variable {c : Setup} {J P B L N : ℕ} {ω : Inputs} {z x y : Point} {H p : ℝ}

def factor (P : ℕ) : ℝ := 2 * (2*joinBound P * ((↑(2*margin 2 P+1:ℕ):ℝ)^2)) + 2*joinBound P

theorem factor_pos (P : ℕ) : 0 < factor P := by
  have := joinBound_pos P
  unfold factor
  positivity

def costly (c : Setup) (P B : ℕ) (H : ℝ) (z : Point) : Set Inputs :=
  {ω | H*B ≤ factor P * budget c P B z ω}

theorem costly_event (c : Setup) (P B : ℕ) (H : ℝ) (z : Point) :
    Activation.Event (box c.f (c.base z) (40*B+Junction.radius P)) (costly c P B H z) :=
  ⟨measurableSet_le measurable_const (measurable_const.mul (budget_measurable _ _ _ _)),
    (budget_uses c P B z).comp (fun q => H*B ≤ factor P*q)⟩

theorem costly_rare (P : ℕ) (hp : 0 < p) :
    ∃ H > (0:ℝ), ∀ (c : Setup) (B : ℕ), 0 < B → ∀ z,
      (inputs c.Λ).real (costly c P B H z) ≤ p := by
  have hf := factor_pos P
  have hl := listBound_pos P
  let H := 21*factor P*listBound P/p
  have hh : 0 < H := by unfold H; positivity
  refine ⟨H,hh,fun c B hb z => ?_⟩
  obtain ⟨hi,hm⟩ := c.light_list P z (20*B)
  have hbound : ∫ ω, budget c P B z ω ∂inputs c.Λ ≤ listBound P * (21*B) := by
    apply hm.trans
    apply mul_le_mul_of_nonneg_left _ hl.le
    push_cast
    linarith [show (1:ℝ) ≤ B by exact_mod_cast hb]
  apply (mul_le_mul_iff_right₀ (show 0 < H*B by positivity)).mp
  refine (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => mul_nonneg hf.le (budget_nonneg c P B z ω))
    (hi.const_mul _) _).trans ?_
  change (∫ ω, factor P * budget c P B z ω ∂inputs c.Λ) ≤ _
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hbound hf.le).trans_eq
  unfold H
  field_simp

theorem paid (hd : margin 2 P ≤ B) (hz : Lattice.distance z x ≤ 2*B)
    {x' y' : Point} {w : List Point} (h : Plan J x' y' w)
    (hs : Lattice.distance z x' + (y'.1-x'.1).toNat ≤ 20*B)
    (he : ω ∉ costly c P B H z) :
    2*c.localBudget P (margin 2 P) x ω + c.chargeList P w ω ≤ H*B := by
  have hb : factor P * budget c P B z ω < H*B := lt_of_not_ge he
  unfold factor at hb
  linarith only [hb,total_le hd hz c P ω,plan_le h hs c P ω]

variable {a : Marked}

theorem tile_square (c : Setup) (a : Marked) : a.point ∈ c.square (c.tile a.point) 2 :=
  c.around_square _ 0 (by simp [Setup.around,Lattice.distance])

theorem to_start (hs : Spacing J P) (hd : margin 2 P ≤ B)
    (ha : Panels.Contact c P ω a) (hz : Lattice.distance z (c.tile a.point) ≤ 2*B)
    (he : ω ∉ costly c P B H z) :
    c.Linked ω a (c.junction P (future (8*B) z) ω) (H*B) univ := by
  have hm := hs.wide
  have h₁ := hd
  unfold margin at h₁
  have h₂ := distance_bounds.mp hz
  have hk : Slow J (future (margin 2 P) (c.tile a.point)) (future (8*B) z) := by
    simp only [Slow,future,Nat.cast_mul,Nat.cast_ofNat,abs_eq_max_neg] at h₂ ⊢
    omega
  simp only [abs_le] at h₂
  obtain ⟨w,hw⟩ := hk.plan hs
  obtain ⟨d,had⟩ := ha
  have hl := (Setup.outgoing hs (le_refl _) had (tile_square c a)).mono le_rfl (subset_univ _)
  refine (hl.append (c.connect_free hs hw ω)).mono (paid hd hz hw ?_ he) (Subset.refl _)
  have ht := distance_add hz (future_near (margin 2 P) (c.tile a.point))
  simp only [future,Nat.cast_mul,Nat.cast_ofNat] at ht ⊢
  omega

theorem from_end (hs : Spacing J P) (hd : margin 2 P ≤ B)
    (ha : Panels.Contact c P ω a) (hz : Lattice.distance z (c.tile a.point) ≤ 2*B)
    (he : ω ∉ costly c P B H z) :
    c.Linked ω (c.junction P (past (8*B) z) ω) a (H*B) univ := by
  have hm := hs.wide
  have h₁ := hd
  unfold margin at h₁
  have h₂ := distance_bounds.mp hz
  have hk : Slow J (past (8*B) z) (past (margin 2 P) (c.tile a.point)) := by
    simp only [Slow,past,Nat.cast_mul,Nat.cast_ofNat,abs_eq_max_neg] at h₂ ⊢
    omega
  simp only [abs_le] at h₂
  obtain ⟨w,hw⟩ := hk.plan hs
  obtain ⟨d,had⟩ := ha
  have hl := (Setup.incoming hs (le_refl _) had (tile_square c a)).mono le_rfl (subset_univ _)
  refine ((c.connect_free hs hw ω).append hl).mono ?_ (Subset.refl _)
  rw [add_comm]
  apply paid hd hz hw _ he
  have ht := past_near (8*B) z
  simp only [past,Nat.cast_mul,Nat.cast_ofNat] at ht ⊢
  omega

end
end KPZ.Access
