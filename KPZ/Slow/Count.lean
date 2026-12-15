module

public import KPZ.Access.Tours

@[expose] public section

namespace KPZ.SlowIntervals

open MeasureTheory Set Filter Penalty Road Local Junction Tests Activation Trials Access
open scoped Classical
noncomputable section

variable {c : Setup} {J P T B t R r Q m N i : ℕ} {z x : Point} {ω : Inputs}
  {k : ℤ} {H p A v u L ε : ℝ} {Z : Finset Point} {S : Set Point} {G D : Inputs → ℝ}

def rangeSize (R Q : ℕ) := 2*padding R Q

def classes (R Q : ℕ) : ℝ := ((rangeSize R Q:ℝ)+1)^2

def opportunities (c : Setup) (P T B t R r Q : ℕ) (v u : ℝ) (G : Inputs → ℝ)
    (Z : Finset Point) (ω : Inputs) :=
  ∑ k ∈ choices B t R Q v, ∑ z ∈ Z, hit c P T B t R r u G z k ω

theorem opportunities_int (hg : UnitTest G) (c : Setup) (P T B t R r Q : ℕ)
    (v u : ℝ) (Z : Finset Point) :
    Integrable (opportunities c P T B t R r Q v u G Z) (inputs c.Λ) :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (hit_unit hg _ _ _ _ _ _ _ _ _ _).int _

theorem opportunities_nonneg (hg : UnitTest G) (c : Setup) (P T B t R r Q : ℕ)
    (v u : ℝ) (Z : Finset Point) (ω : Inputs) :
    0 ≤ opportunities c P T B t R r Q v u G Z ω :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    ((hit_unit hg _ _ _ _ _ _ _ _ _ _).bounds _).1

theorem one_offset (hB : nodeRadius P ≤ B) (hT : B ≤ T) (hQ : T ≤ Q*B)
    (ht : t ≤ T) (ht' : 4*nodeRadius P < t) (hj : |k*(B:ℤ)| ≤ (R:ℤ)*t)
    (hg : UnitTest G) (hm : ∀ z ∈ Z, Increasing (zone c T B t R z) G)
    (hr : 0 < r) (hc : (Z.card:ℝ) ≤ (L*m)^2)
    (hp : (∫ ω, G ω ∂inputs c.Λ) ≤ L^2/r) (u : ℝ) :
    (∫ ω, ∑ z ∈ Z, hit c P T B t R r u G z k ω ∂inputs c.Λ) ≤
      classes R Q * (L^2*m*threshold r) := by
  let d := rangeSize R Q
  let pick := Lattice.residue d
  let I (j) := Z.filter fun z => pick z = j
  have hb : 0 < B := by unfold nodeRadius Junction.radius at hB; omega
  have h (j) : (∫ ω, ∑ z ∈ I j, hit c P T B t R r u G z k ω ∂inputs c.Λ) ≤
      L^2*m*threshold r := by
    have hd : (I j : Set Point).PairwiseDisjoint (frameBox c T B R Q) := by
      intro x hx y hy hne
      apply separated _ hb hT
      exact lt_of_not_ge fun he => hne (Lattice.residue_near
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he)
    have hc' := (Nat.cast_le.mpr (Finset.card_filter_le Z (fun z => pick z = j))).trans hc
    exact block (A := fun z => attempt c P T B t R r u z k)
      (B := zone c T B t R) (fun _ _ => trial_unit _ _ _ _ _ _ _ _) hg
      (fun _ _ => attempt_frame c hB hQ ht hj r u _) hd (fun _ _ => varied_finite _ _ _ _)
      (fun _ _ => trial_increasing _ ht' _ _ _ _ _) (fun z hz => hm z (Finset.mem_filter.mp hz).1)
      (by positivity) (Nat.cast_nonneg _) hc' hp
  have hi (j) : Integrable (fun ω => ∑ z ∈ I j, hit c P T B t R r u G z k ω) (inputs c.Λ) :=
    integrable_finsetSum _ (fun _ _ => (hit_unit hg _ _ _ _ _ _ _ _ _ _).int _)
  have he (ω : Inputs) : ∑ z ∈ Z, hit c P T B t R r u G z k ω =
      ∑ j, ∑ z ∈ I j, hit c P T B t R r u G z k ω :=
    (Finset.sum_fiberwise Z pick (fun z => hit c P T B t R r u G z k ω)).symm
  simp_rw [he]
  rw [integral_finsetSum _ fun j _ => hi j]
  apply (Finset.sum_le_sum (fun j _ => h j)).trans
  simp [classes,d,sq]



end
end KPZ.SlowIntervals
