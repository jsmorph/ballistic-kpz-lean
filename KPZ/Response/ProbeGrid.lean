module

public import KPZ.Response.ProbePath

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Harris ProbabilityTheory

namespace Ramp

open Exposure Usable Calibration

variable {t : ℝ≥0} {n L R : ℕ} {D : ℝ} {z : ℤ}

def center (t : ℝ≥0) (j : ℤ) := j * (cellSize t : ℤ)

def grid (t : ℝ≥0) (z : ℤ) (R : ℕ) := (window z R).image (index t)

theorem near_center (ht : 0 < t) (x : ℤ) : x ∈ window (center t (index t x)) (cellSize t) := by
  have h : x ∈ cell (cellSize t) (index t x) := mem_cell (cellSize_pos ht) _
  rw [cell,Finset.mem_Ico] at h
  rw [mem_window,center]
  omega

theorem center_distance (t : ℝ≥0) (i j : ℤ) :
    (center t i - center t j).natAbs = (i-j).natAbs * cellSize t := by
  rw [center,center,← sub_mul,Int.natAbs_mul,Int.natAbs_natCast]

theorem grid_card (ht : 0 < t) (z : ℤ) (R : ℕ) :
    ((grid t z R).card : ℝ) ≤ 2*(R / (cellSize t : ℝ))+5 := by
  let m := cellSize t
  let q := R/m + 2
  have hm : 0 < m := cellSize_pos ht
  have h : grid t z R ⊆ window (index t z) q := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    rw [mem_window]
    have h₁ := mem_window.mp (near_center ht x)
    have h₂ := mem_window.mp (near_center ht z)
    rw [mem_window] at hx
    have he : (index t x - index t z).natAbs * m ≤ R+2*m := by
      rw [show m = cellSize t from rfl,← center_distance]
      omega
    rw [show q = (R+2*m)/m from (Nat.add_mul_div_right R 2 hm).symm]
    exact (Nat.le_div_iff_mul_le hm).mpr he
  have hk := Finset.card_le_card h
  rw [window_card] at hk
  have hl : ((R/m:ℕ):ℝ) ≤ R/(m:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self R m
  apply le_trans (Nat.cast_le.mpr hk)
  unfold q
  push_cast
  change _ ≤ 2*(R/(m:ℝ))+5
  linarith only [hl]

def forcing (c : ℤ) (H : ℕ) (A : ℝ) : Set History :=
  {s | ∀ x ∈ window c H, ∀ y ∈ window c H, ∃ v,
    Path s x v ∧ endpoint x v = y ∧ A ≤ score v}

theorem forcing_mono (c : ℤ) (H : ℕ) (A : ℝ) : Increasing (hit (forcing c H A)) := by
  intro r s hrs
  by_cases hr : r ∈ forcing c H A
  · have hs : s ∈ forcing c H A := by
      intro x hx y hy
      obtain ⟨v,hv,he,hh⟩ := hr x hx y hy
      obtain ⟨u,hu,he',hle,_⟩ := hv.insert hrs
      exact ⟨u,hu,he'.trans he,hh.trans (Nat.cast_le.mpr hle)⟩
    simp [hit,hr,hs]
  · rw [hit,Set.indicator_of_notMem hr]
    exact (hit_bounds _ _).1

def coreSize (t : ℝ≥0) (D : ℝ) := ⌈(D+1)*cellSize t⌉₊

def target (t : ℝ≥0) (D : ℝ) := speed*t + (D+2)*beta t

def test (t : ℝ≥0) (D : ℝ) (L : ℕ) (i : Fin n × ℤ) : Probe n :=
  ⟨i.1,window (center t i.2) (L*cellSize t),
    forcing (center t i.2) (coreSize t D) (target t D)⟩

def tests (t : ℝ≥0) (n : ℕ) (z : ℤ) (R : ℕ) :=
  (Finset.univ : Finset (Fin n)) ×ˢ grid t z R

theorem contained (ht : 0 < t) (hR : (L+1)*cellSize t ≤ R) (D : ℝ) {i : Fin n × ℤ}
    (hi : i ∈ tests t n z R) : (test t D L i).region ⊆ window z (2*R) := by
  intro y hy
  obtain ⟨i,j⟩ := i
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hi).2
  have hc := mem_window.mp (near_center ht x)
  rw [Nat.succ_mul] at hR
  change y ∈ window (center t (index t x)) (L*cellSize t) at hy
  rw [mem_window] at hx hy ⊢
  omega

theorem overlap (ht : 0 < t) (L : ℕ) (D : ℝ) (S : Finset (Fin n × ℤ)) :
    Overlap S (test t D L) (4*(L:ℝ)+1) := by
  intro i _
  let T := ({i.1} : Finset (Fin n)) ×ˢ window i.2 (2*L)
  refine ⟨S ∩ T,Finset.inter_subset_left,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
    rw [show T.card = 2*(2*L)+1 from by simp [T,window_card]]
    push_cast
    ring_nf
    exact le_rfl
  · intro j hj hnot
    by_cases h : i.1 = j.1
    · right
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      apply hnot
      refine Finset.mem_inter.mpr ⟨hj,Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h.symm,?_⟩⟩
      rw [mem_window]
      apply le_of_mul_le_mul_right _ (cellSize_pos ht)
      rw [← center_distance,mul_assoc]
      change x ∈ window (center t i.2) (L*cellSize t) at hx
      change x ∈ window (center t j.2) (L*cellSize t) at hy
      rw [mem_window] at hx hy
      omega
    exact Or.inl h

theorem window_iff {x y : ℤ} {r : ℕ} : x ∈ window y r ↔ |(x:ℝ)-y| ≤ r := by
  rw [mem_window,← Int.ofNat_le,Int.natCast_natAbs]
  norm_cast

theorem core (ht : 0 < t) (hD : 0 ≤ D) {x y : ℤ} {k : ℕ} (hg : Good t D x y k) :
    x ∈ window (center t (index t x)) (coreSize t D) ∧
    y ∈ window (center t (index t x)) (coreSize t D) := by
  have hx := window_iff.mp (near_center ht x)
  have hx' := abs_le.mp hx
  have hy := abs_le.mp hg.1
  have hm := mul_nonneg hD (Nat.cast_nonneg (α := ℝ) (cellSize t))
  have hr := Nat.le_ceil ((D+1)*cellSize t)
  rw [window_iff,window_iff,abs_le,abs_le,coreSize]
  constructor <;> constructor <;> linarith only [hx',hy,hm,hr]

end Ramp

end Response

end
end KPZ
