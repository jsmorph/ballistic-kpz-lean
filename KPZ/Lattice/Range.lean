module

public import KPZ.Lattice.Lists
public import Mathlib.Data.Int.ModEq

@[expose] public section

namespace KPZ.Lattice

open MeasureTheory ProbabilityTheory Penalty Real Set
open scoped Classical
noncomputable section

def digit (R : ℕ) (a : ℤ) : Fin (R+1) :=
  ⟨(a % ((R+1:ℕ):ℤ)).toNat,by
    have h := Int.emod_lt_of_pos a (show 0 < ((R+1:ℕ):ℤ) by omega)
    omega⟩

def residue (R : ℕ) (x : Point) := (digit R x.1,digit R x.2)

theorem digit_inj {R : ℕ} {a b : ℤ} (h : digit R a = digit R b)
    (he : (b-a).natAbs ≤ R) : a = b := by
  have hv := congrArg Fin.val h
  simp only [digit] at hv
  have hn : ((R+1:ℕ):ℤ) ≠ 0 := by omega
  have hmod : a ≡ b [ZMOD ((R+1:ℕ):ℤ)] := by
    unfold Int.ModEq
    have := Int.emod_nonneg a hn
    have := Int.emod_nonneg b hn
    omega
  have hd := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hmod.dvd (by omega)
  omega

theorem residue_near {R : ℕ} {x y : Point} (h : residue R x = residue R y)
    (he : distance x y ≤ R) : x = y := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp he
  exact Prod.ext (digit_inj (congrArg Prod.fst h) h₁) (digit_inj (congrArg Prod.snd h) h₂)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Z : Point → Ω → ℝ} {p : ℝ → ℝ} {R : ℕ}

/-- Independence of every finite set separated by more than R. -/
def RangeBound (μ : Measure Ω) (Z : Point → Ω → ℝ) (R : ℕ) :=
  ∀ S : Finset Point, (S : Set Point).Pairwise (fun x y => R < distance x y) →
    IndependentOn μ Z S

theorem RangeBound.sublattice (h : RangeBound μ Z R) (S : Finset Point) (i) :
    IndependentOn μ Z (S.filter fun y => residue R y = i) := by
  apply h
  intro x hx y hy hne
  exact lt_of_not_ge fun he => hne (residue_near
    ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he)

def uniformTail (μ : Measure Ω) (Z : Point → Ω → ℝ) (u : ℝ) :=
  ⨆ y, μ.real (above Z u y)

variable [IsProbabilityMeasure μ]

theorem le_uniformTail (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Point → Ω → ℝ)
    (u : ℝ) (y : Point) : μ.real (above Z u y) ≤ uniformTail μ Z u := by
  apply le_ciSup _ y
  exact ⟨1,by rintro _ ⟨i,rfl⟩; exact measureReal_le_one⟩

theorem RangeBound.sparse (h : RangeBound μ Z R)
    (hZ : ∀ y, Measurable (Z y)) (hn : ∀ y ω, 0 ≤ Z y ω)
    (hi : IntegrableOn (fun u => √(uniformTail μ Z u)) (Ioi 0)) (z L b) :
    Integrable (fun ω => bestList z L b (fun y => Z y ω)) μ ∧
      (∫ ω, bestList z L b (fun y => Z y ω) ∂μ) ≤
        24*b*(R+1)^2*(L+1)*∫ u in Ioi (0:ℝ), √(uniformTail μ Z u) := by
  have hp (u : ℝ) (_ : 0 < u) : 0 ≤ uniformTail μ Z u :=
    measureReal_nonneg.trans (le_uniformTail μ Z u (0,0))
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,sq]
    using sparse_list (residue R) hZ hn hp hi h.sublattice (fun u _ => le_uniformTail μ Z u) z L b

end
end KPZ.Lattice
