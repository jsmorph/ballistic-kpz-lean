module

public import KPZ.Panels.Control
public import KPZ.Panels.Tour

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

variable {c : Setup} {X : ℤ → ℤ} {J P N i : ℕ} {ω : Inputs}
  {a b : Marked} {l t : ℤ} {κ : ℝ} {F : ℕ → ℝ}

theorem distance_steps (hX : steps X) (ht : l ≤ t) :
    |X t-X l| ≤ t-l := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, t = l+n := ⟨(t-l).toNat,by omega⟩
  clear ht
  subst t
  induction n with
  | zero => simp
  | succ n ih =>
    have := abs_le.mp (hX (l+n))
    rw [abs_le] at ih
    rw [Nat.cast_succ,← add_assoc,abs_le]
    omega

theorem peak_time (c : Setup) (X : ℤ → ℤ) (i : ℕ) :
    ∃ t ∈ Finset.Icc (layer c i) (layer c (i+1)),
      peak c X i = (colPath c X t-atRow c X i).natAbs := by
  obtain ⟨x,hx,hp⟩ := peak_spec c X i
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨t,ht,hp⟩

theorem peak_le (hX : steps X) (c : Setup) (i : ℕ) : peak c X i ≤ c.f.layers := by
  obtain ⟨t,ht,hp⟩ := peak_time c X i
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp ht
  have hv := abs_le.mp (distance_steps (col_steps c hX) h₁)
  rw [layer,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at h₂
  rw [hp]
  change (colPath c X t-colPath c X (layer c i)).natAbs ≤ _
  have h : t ≤ layer c i+c.f.layers := h₂
  omega

theorem enclose (hs : Spacing J P) (ω : Inputs) (hX : steps X)
    (ht : l ≤ t) (hl : 2*J ≤ moment c l) (hu : moment c t+2*J < N) :
    ∃ a b, Active c P ω X N a ∧ Active c P ω X N b ∧
      a.point.height ≤ 2*l ∧ 2*t ≤ b.point.height ∧
      moment c l-2*J ≤ c.row a.point ∧ c.row b.point ≤ moment c t+2*J ∧
      |c.column a.point-colPath c X l| ≤ 2*(J:ℤ) ∧
      |c.column b.point-colPath c X t| ≤ 2*(J:ℤ) := by
  obtain ⟨a,ha,hl',ha',hx⟩ := past hs ω hX c l
  obtain ⟨b,hb,ht',hb',hy⟩ := future hs ω hX c t
  have he : a.point.height ≤ b.point.height := by omega
  have h₀ := height_start (c := c) (v := a.point) (by omega)
  have h₁ := height_end (c := c) (N := N) (v := b.point) (by omega)
  exact ⟨a,b,⟨ha,h₀,he.trans h₁⟩,⟨hb,h₀.trans he,h₁⟩,hl',ht',ha',hb',hx,hy⟩

theorem travel_error (ha : |c.column a.point-colPath c X l| ≤ 2*(J:ℤ))
    (hb : |c.column b.point-colPath c X t| ≤ 2*(J:ℤ)) :
    |(colPath c X t:ℝ)-colPath c X l| ≤ travel c a b + 4*J := by
  unfold travel
  rw [abs_le] at ha hb
  exact_mod_cast (show |colPath c X t-colPath c X l| ≤
    |c.column b.point-c.column a.point| + 4*(J:ℤ) by
      rw [abs_eq_max_neg,abs_eq_max_neg]; omega)

theorem peak_contacts (hs : Spacing J P) (ω : Inputs) (hX : steps X)
    (hl : 2*J ≤ i) (hu : i+1+2*J < N) (c : Setup) :
    ∃ a b, Active c P ω X N a ∧ Active c P ω X N b ∧
      a.point.height ≤ b.point.height ∧ i ≤ index c a+2*J ∧ index c b ≤ i+1+2*J ∧
      (peak c X i:ℝ) ≤ travel c a b + 4*J := by
  obtain ⟨t,ht,hp⟩ := peak_time c X i
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp ht
  have hm := moment_mono c h₂
  rw [moment_layer] at hm
  obtain ⟨a,b,ha,hb,ha',hb',hr,hs',hx,hy⟩ :=
    enclose hs ω hX (c := c) (N := N) h₁ (by rw [moment_layer]; omega) (by omega)
  rw [moment_layer,← ha.row] at hr
  rw [← hb.row] at hs'
  refine ⟨a,b,ha,hb,by omega,by omega,by omega,?_⟩
  rw [hp,Comparison.abs_cast,Int.cast_sub]
  exact travel_error hx hy

def shiftBy (J : ℕ) := 4*J+2

def widthAt (J : ℕ) := 2*shiftBy J+2*J+1

def Anchored (c : Setup) (J P : ℕ) (ω : Inputs) (X : ℤ → ℤ) (N : ℕ) (A : ℕ → Marked) :=
  ∀ i, i+2*J < N → Active c P ω X N (A i) ∧ i ≤ index c (A i) ∧ index c (A i) ≤ i+2*J

theorem anchors (hs : Spacing J P) (ω : Inputs) (hX : steps X) (N : ℕ) (c : Setup) :
    ∃ A, Anchored c J P ω X N A := by
  have h (i : ℕ) : ∃ a, i+2*J < N →
      Active c P ω X N a ∧ i ≤ index c a ∧ index c a ≤ i+2*J := by
    by_cases hi : i+2*J < N
    · obtain ⟨a,ha,h₁,h₂,_⟩ := anchor hs ω hX hi c
      exact ⟨a,fun _ => ⟨ha,h₁,h₂⟩⟩
    exact ⟨bare X 0,fun h => (hi h).elim⟩
  exact ⟨fun i => (h i).choose,fun i => (h i).choose_spec⟩

theorem control_span (hh : control c P ω X N κ 0 F) (hm : Monotone F)
    (ha : Active c P ω X N a) (hb : Active c P ω X N b) (ht : a.point.height ≤ b.point.height)
    {i j : ℕ} (hl : i ≤ index c a) (hu : index c b < j) :
    κ*travel c a b ≤ debit c X ω b-debit c X ω a + F j-F i := by
  linarith only [hh a b ha hb ht,hm hl,hm (Nat.succ_le_of_lt hu)]

theorem peak_shift (hs : Spacing J P) (hX : steps X) (hκ : 0 ≤ κ)
    {A : ℕ → Marked} (hA : Anchored c J P ω X N A)
    (hh : control c P ω X N κ 0 F) (hm : Monotone F) (hi : i+widthAt J ≤ N) :
    κ*peak c X (i+shiftBy J) ≤
      debit c X ω (A (i+2*shiftBy J))-debit c X ω (A i) +
        3*(F (i+widthAt J)-F i) + 4*κ*J := by
  have ht : 4*J+2 = shiftBy J := rfl
  have hw : 2*shiftBy J+2*J+1 = widthAt J := rfl
  obtain ⟨ha,h₁,h₂⟩ := hA i (by omega)
  obtain ⟨hb,h₃,h₄⟩ := hA (i+2*shiftBy J) (by omega)
  obtain ⟨a,b,hx,hy,he,h₅,h₆,hp⟩ := peak_contacts hs ω hX (i := i+shiftBy J) (N := N)
    (by omega) (by omega) c
  have := index_le c he
  have h₇ := (index_lt ha hx (by omega)).le
  have h₈ := (index_lt hy hb (by omega)).le
  have hx' := control_span hh hm ha hx h₇ h₁ (j := i+widthAt J) (by omega)
  have hy' := control_span hh hm hx hy he (i := i) (j := i+widthAt J) (by omega) (by omega)
  have hz' := control_span hh hm hy hb h₈ (i := i) (j := i+widthAt J) (by omega) (by omega)
  have hn (a b : Marked) : 0 ≤ κ*travel c a b := mul_nonneg hκ (abs_nonneg _)
  linarith only [hx',hy',hz',mul_le_mul_of_nonneg_left hp hκ,hn (A i) a,hn b (A (i+2*shiftBy J))]

end
end KPZ.Panels
