module

public import KPZ.Panels.Clip

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction KPZ.Lattice

def bit (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem bit_true {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]

theorem bit_false {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit,h]

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by
  unfold bit
  split <;> norm_num

theorem bit_le (p : Prop) : bit p ≤ 1 := by
  unfold bit
  split <;> norm_num

def Screen (c : Setup) (J P R : ℕ) (κ ξ : ℝ) (s : ℤ) (ω : Inputs) (B : ℤ → Prop) :=
  ∀ i, ¬ B i → ∀ x y a b q w, c.Available P x ω a → c.Available P y ω b →
    c.Follows ω a b q w → (∀ v ∈ a.point::w, v ∈ Lower.rect c (s,i*R) (4*J) (2*R)) →
    κ*travel c a b - ξ*R ≤ q

def lost (P R : ℕ) (κ ξ A : ℝ) (p : Prop) :=
  ξ*R + 2*κ*depth P + A + (4*κ+2*A)*R*bit p

def spill (c : Setup) (P : ℕ) (A : ℝ) (s l h : ℤ) (ω : Inputs) :=
  ∑ i ∈ Finset.Icc l h, high A (bill c P (s,i) ω)

variable {c : Setup} {J P R : ℕ} {s l h k : ℤ} {ω : Inputs} {κ ξ A : ℝ} {B : ℤ → Prop}

theorem le_high (hA : 0 ≤ A) (x : ℝ) : x ≤ A + high A x := by
  unfold high
  split <;> linarith

theorem spill_nonneg (hA : 0 ≤ A) :
    0 ≤ spill c P A s l h ω :=
  Finset.sum_nonneg fun _ _ => high_nonneg hA _

theorem spill_single (hA : 0 ≤ A) (hl : l ≤ k) (hh : k ≤ h) :
    bill c P (s,k) ω ≤ A + spill c P A s l h ω :=
  (le_high hA _).trans (add_le_add le_rfl
    (Finset.single_le_sum (fun i _ => high_nonneg hA (bill c P (s,i) ω))
      (Finset.mem_Icc.mpr ⟨hl,hh⟩)))

theorem spill_cut (hl : l ≤ k) (hh : k < h) :
    spill c P A s l h ω = spill c P A s l k ω + spill c P A s (k+1) h ω :=
  sum_cut _ hl hh

theorem narrow_strip (w : Piece c J P s l h ω) (hR : depth P ≤ R)
    (hu : l/(R:ℤ) = h/(R:ℤ)) (v : Vertex) (hv : v ∈ w.a.point::w.p) :
    v ∈ Lower.rect c (s,l/(R:ℤ)*R) (4*J) (2*R) := by
  have hp : 0 < (R:ℤ) := by unfold depth at hR; omega
  have h₁ := Int.ediv_mul_le l hp.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self h hp
  rw [← hu,add_mul,one_mul] at h₂
  have hc := w.columns v hv
  have := w.rows v hv
  simp only [inside,Lower.rect,Set.mem_ofPred_eq,abs_le] at hc ⊢ this
  omega

theorem coarse_one (hs : Spacing J P) (hR : depth P ≤ R) (hκ : 0 ≤ κ)
    (hξ : 0 ≤ ξ) (hA : 0 ≤ A) (hb : Screen c J P R κ ξ s ω B)
    (w : Piece c J P s l h ω) (hl : l ≤ h) (hu : l/(R:ℤ) = h/(R:ℤ)) :
    κ*travel c w.a w.b ≤ w.q + ξ*R + (4*κ+2*A)*R*bit (B (l/R)) + 2*spill c P A s l h ω := by
  have hw := narrow_strip w hR hu
  by_cases hv : B (l/R)
  · have hp : 0 < (R:ℤ) := by unfold depth at hR; omega
    have h₁ := Int.ediv_mul_le l hp.ne'
    have h₂ := Int.lt_ediv_add_one_mul_self h hp
    rw [← hu,add_mul,one_mul] at h₂
    have hc : (Finset.Icc l h).card ≤ R := by rw [Int.card_Icc]; omega
    have hx : travel c w.a w.b ≤ 4*R := by
      have hx := abs_le.mp (hw _ List.mem_cons_self).2
      have hy := abs_le.mp (hw _ w.path.last).2
      unfold travel
      exact_mod_cast (show |c.column w.b.point-c.column w.a.point| ≤ 4*(R:ℤ) by
        rw [abs_le]
        omega)
    have ht : ∑ i ∈ Finset.Icc l h, bill c P (s,i) ω ≤ R*A + spill c P A s l h ω := by
      apply (Finset.sum_le_sum fun i _ => le_high hA (bill c P (s,i) ω)).trans
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hA) le_rfl
    rw [bit_true hv]
    linarith only [fine hs w hl,ht,mul_le_mul_of_nonneg_left hx hκ,
      mul_nonneg hξ (Nat.cast_nonneg (α := ℝ) R)]
  · obtain ⟨x,hx⟩ := w.ha
    obtain ⟨y,hy⟩ := w.hb
    have hm := hb _ hv x y _ _ _ _ hx hy w.path hw
    rw [bit_false hv]
    linarith only [hm,spill_nonneg (c := c) (P := P) (s := s) (l := l) (h := h) (ω := ω) hA]

theorem coarse (hs : Spacing J P) (hR : depth P ≤ R) (hκ : 0 ≤ κ)
    (hξ : 0 ≤ ξ) (hA : 0 ≤ A) (hb : Screen c J P R κ ξ s ω B)
    (w : Piece c J P s l h ω) (hl : l ≤ h) :
    κ*travel c w.a w.b ≤ w.q +
      (∑ i ∈ Finset.Icc (l/(R:ℤ)) (h/(R:ℤ)), lost P R κ ξ A (B i)) +
      3*spill c P A s l h ω := by
  have hp : 0 < (R:ℤ) := by unfold depth at hR; omega
  have hle := Int.ediv_le_ediv hp hl
  obtain ⟨n,hn⟩ : ∃ n : ℕ, h/(R:ℤ) = l/(R:ℤ)+n :=
    ⟨(h/(R:ℤ)-l/(R:ℤ)).toNat,by omega⟩
  clear hle
  induction n generalizing l with
  | zero =>
    have hu : l/(R:ℤ) = h/(R:ℤ) := by omega
    rw [← hu,Finset.Icc_self,Finset.sum_singleton,lost]
    linarith only [coarse_one hs hR hκ hξ hA hb w hl hu,hA,
      mul_nonneg hκ (Nat.cast_nonneg (α := ℝ) (depth P)),
      spill_nonneg (c := c) (P := P) (s := s) (l := l) (h := h) (ω := ω) hA]
  | succ n ih =>
    let i := l/(R:ℤ)
    let k := (i+1)*R-1
    have hk : k+1 = (i+1)*R := sub_add_cancel _ _
    have ht : l ≤ k := by
      have : l < (i+1)*R := Int.lt_ediv_add_one_mul_self l hp
      omega
    have he : i < h/(R:ℤ) := by unfold i; omega
    have hu : k < h := by
      have := (Int.le_ediv_iff_mul_le hp).mp (show i+1 ≤ h/(R:ℤ) by omega)
      omega
    have h₁ : l/(R:ℤ) = k/(R:ℤ) := by
      refine le_antisymm (Int.ediv_le_ediv hp ht) ?_
      exact Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul hp).mpr
        (show k < (i+1)*R by omega))
    have h₂ : (k+1)/(R:ℤ) = i+1 := by rw [hk,Int.mul_ediv_cancel _ hp.ne']
    obtain ⟨u,v,hq,hx⟩ := clip hs w ht hu
    have hl' := coarse_one hs hR hκ hξ hA hb u ht h₁
    have hr' := ih v (by omega) (by rw [h₂]; unfold i; omega)
    rw [h₂] at hr'
    rw [sum_start _ he,spill_cut ht hu,lost]
    have hb' := spill_single (c := c) (P := P) (s := s) (ω := ω) hA ht le_rfl
    unfold i at hr' ⊢
    linarith only [hl',hr',hq,mul_le_mul_of_nonneg_left hx hκ,hb']

end
end KPZ.Panels
