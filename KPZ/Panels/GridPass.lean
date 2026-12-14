module

public import KPZ.Panels.GridField

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice

def broad (c : Setup) (X : ℤ → ℤ) (R T i : ℕ) :=
  variation c X (i*T) + R*T < variation c X ((i+3)*T)

variable {c : Setup} {X : ℤ → ℤ} {N R T i j P : ℕ} {a b : Marked}
  {κ K ξ : ℝ} {ω : Inputs} {v : Vertex}

theorem blocks_trim (ht : 0 < T) (hn : 4*T ≤ N) :
    blocks N T + 3 = N/T := by
  have := (Nat.le_div_iff_mul_le ht).mpr hn
  unfold blocks
  omega

theorem broad_cost (c : Setup) (X : ℤ → ℤ) (R T i : ℕ) :
    R*T*bit (broad c X R T i) ≤
      (variation c X ((i+3)*T):ℝ) - variation c X (i*T) := by
  by_cases h : broad c X R T i
  · rw [bit_true h,mul_one,le_sub_iff_add_le,add_comm]
    exact_mod_cast (le_of_lt (show variation c X (i*T)+R*T < variation c X ((i+3)*T) from h))
  rw [bit_false h,mul_zero]
  exact sub_nonneg.mpr (Nat.cast_le.mpr ((variation_mono c X).monotone
    (Nat.mul_le_mul_right _ (by omega))))

theorem broad_sum (c : Setup) (X : ℤ → ℤ) (R : ℕ) (ht : 0 < T) (hn : 4*T ≤ N) :
    R*(T*∑ i ∈ Finset.range (blocks N T), bit (broad c X R T i)) ≤
      3*variation c X N := by
  rw [← mul_assoc,Finset.mul_sum]
  apply (Finset.sum_le_sum fun i _ => broad_cost c X R T i).trans
  have h : ∀ i < 3, (variation c X ((blocks N T+i)*T):ℝ) - variation c X (i*T) ≤
      variation c X N := by
    intro i hi
    apply (sub_le_self _ (Nat.cast_nonneg _)).trans
    apply Nat.cast_le.mpr
    apply (variation_mono c X).monotone
    have := blocks_trim ht hn
    exact (Nat.le_div_iff_mul_le ht).mp (by omega)
  simpa only [Nat.cast_ofNat] using
    shift_le (fun j => (variation c X (j*T):ℝ)) (blocks N T) 3 h

theorem after_layer (hl : (i:ℤ) ≤ c.row v) : layer c i ≤ before v := by
  have hv : (cell v).1 = before v := by cases v <;> rfl
  have hm := mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg c.f.layers)
  exact hm.trans ((c.layer_range v).1.trans_eq hv)

theorem before_layer (hu : c.row v < j) : before v < layer c j :=
  moment_lt (c := c) (by rw [moment_layer,← row_moment]; exact hu)

theorem path_box (hv : Through X v) (ht : 0 < T)
    (hl : (↑(i*T):ℤ) ≤ c.row v) (hu : c.row v < ↑((i+3)*T))
    (hb : ¬broad c X R T i) :
    v ∈ gridBox c R T (gridPoint c X T i) := by
  have hm : tileAt c X (before v) ∈ segment c X (i*T) ((i+3)*T) :=
    Finset.mem_image.mpr ⟨_,Finset.mem_Icc.mpr ⟨after_layer hl,(before_layer hu).le⟩,rfl⟩
  have hh := piece_range (Nat.mul_le_mul_right _ (by omega)) hm
  change (colPath c X (before v)-atRow c X (i*T)).natAbs + _ ≤ _ at hh
  have hx := abs_le.mp (col_near c hv)
  have ht' : 0 < (T:ℤ) := by omega
  have hd := (Int.ediv_eq_iff_of_pos ht').mp
    (rfl : atRow c X (i*T)/(T:ℤ) = atRow c X (i*T)/T)
  change distance (scalePoint T (gridPoint c X T i)) (c.tile v) ≤ (R+3)*T
  rw [distance_bounds]
  unfold broad at hb
  simp only [scalePoint,gridPoint,Setup.tile,abs_le,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat,add_mul] at hl hu ⊢
  have := Int.mul_nonneg (Int.natCast_nonneg R) ht'.le
  omega

theorem price_pass (hX : steps X) (ht : 0 < T) (ha : Active c P ω X N a)
    (hb : Active c P ω X N b) (he : a.point.height ≤ b.point.height)
    (hl : i*T ≤ index c a) (hu : index c b < (i+3)*T)
    (hs : ¬broad c X R T i)
    (hm : ¬gridMiss c P R T κ K ξ (gridPoint c X T i) ω) :
    κ*travel c a b - K*((index c b:ℝ)-index c a) ≤
      debit c X ω b-debit c X ω a + ξ*T := by
  obtain ⟨p,hp,hv⟩ := debit_follows hX c ω (a := a) (b := b) ha.1.2 hb.1.2 ha.2.1 he
  obtain ⟨_,hx⟩ := ha.1.1
  obtain ⟨_,hy⟩ := hb.1.1
  have hq : ∀ v ∈ a.point::p, v ∈ gridBox c R T (gridPoint c X T i) := by
    intro v hw
    obtain ⟨h₁,h₂⟩ := hp.between hw
    apply path_box (hv _ hw) ht _ _ hs
    · exact (Int.ofNat_le.mpr hl).trans (ha.row.trans_le (c.row_mono h₁))
    exact (c.row_mono h₂).trans_lt (hb.row.symm.trans_lt (Int.ofNat_lt.mpr hu))
  have h := Lower.pass_abs hx hy hp hq hm
  rw [← ha.row,← hb.row,Int.cast_natCast,Int.cast_natCast] at h
  unfold travel
  linarith only [h]

end
end KPZ.Panels
