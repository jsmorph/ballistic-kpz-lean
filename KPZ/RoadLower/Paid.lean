module

public import KPZ.RoadLower.Bundle
public import KPZ.Road.Bonus
public import KPZ.MeshCut

@[expose] public section

namespace KPZ.RoadLower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α a b c p q s t u : ℝ} {i j k m n r N R Λ : ℕ}
  {x y z w : ℤ} {D : Box}

open Penalty Road Barrier

variable {h l : ℤ} {Z : Environment} {X : ℤ → ℤ} {B : Block n}

def Paid (D : Box) (Z : Environment) (X : ℤ → ℤ) (h : ℤ) (n : ℕ) :=
  ∀ i : ℤ, h ≤ i → i < h+n →
    X i ∈ D ∧ |X (i+1)-X i| ≤ 1 ∧ (Z i (X i) = true ∨ X (i+1) = X i)

theorem Paid.part (hp : Paid D Z X h n) (hi : h ≤ l) (hj : l+m ≤ h+n) :
    Paid D Z X l m :=
  fun i hi' hj' => hp i (hi.trans hi') (hj'.trans_le hj)

abbrev Bits (D : Box) (n : ℕ) := Fin n → D → Bool

def sample (D : Box) (B : Block n) : Bits D n := fun i x => B i x.val

@[fun_prop] theorem measurable_sample (n : ℕ) (D : Box) : Measurable (sample (n := n) D) :=
  Measurable.of_eval fun i => Measurable.of_eval fun x =>
    (measurable_pi_apply x.val).comp (measurable_pi_apply i)

theorem paid_step {ξ : Slice} (hc : Consistent ξ)
    (hb : ∀ x ∈ D, Z h x = bits ξ x) (hp : Paid D Z X h 1) (Λ : ℕ) :
    ∃ k : ℕ, Leg (ξ D) (X h) (X (h+1)) k ∧
      Penalty.v Λ*(tau Λ:ℝ)-k ≤ stepCost Λ Z h (X h) (X (h+1)) := by
  obtain ⟨hx,hy,ht⟩ := hp h le_rfl (by omega)
  have hh : bits ξ (X h) = true ∨ direction (X h) (X (h+1)) = .stay := by
    rw [← hb _ hx]
    exact ht.imp_right fun h => by simp [direction,h]
  obtain ⟨p,hp,he,hs⟩ := lift_step Λ _ hc hx hh
  rw [direction_dest hy] at he
  refine ⟨_,⟨p,hp,he,le_rfl⟩,?_⟩
  unfold stepCost Penalty.cost
  apply sub_le_sub_left
  simpa only [pay,hb _ hx] using hs

theorem paid_leg {ω : Sample n} (hc : Coherent ω)
    (hb : sample D (Penalty.window Z h n) = sample D (layers ω))
    (hij : i ≤ j) (hj : j ≤ n) (hp : Paid D Z X (h+i) (j-i)) (Λ : ℕ) :
    ∃ k : ℕ, Leg (slab i j ω D) (X (h+i)) (X (h+j)) k ∧
      Penalty.v Λ*(tau Λ:ℝ)*(j-i:ℕ)-k ≤ travel Λ Z X (h+i) (j-i) := by
  induction j,hij using Nat.le_induction with
  | base => exact ⟨0,by simp [Leg.wait],by simp⟩
  | succ j hij ih =>
    have hj' : j < n := hj
    obtain ⟨k,hk,ht⟩ := ih (by omega) (hp.part le_rfl (by omega))
    have hb' (x : ℤ) (hx : x ∈ D) :
        Z (h+j) x = bits (ω ⟨j,hj'⟩) x := congrFun (congrFun hb ⟨j,hj'⟩) ⟨x,hx⟩
    obtain ⟨r,hr,hu⟩ := paid_step (hc ⟨j,hj'⟩) hb' (hp.part (by omega) (by omega)) Λ
    refine ⟨k+r,?_,?_⟩
    · rw [slab_succ hij hj',Nat.cast_succ,← add_assoc]
      exact hk.append hr
    rw [Nat.succ_sub hij,travel_succ,show h+i+↑(j-i:ℕ)=h+j by omega]
    push_cast
    linarith only [ht,hu]


def MoveCost (Λ : ℕ) (S U : Set ℤ) (B : Bits D n) (q : ℝ) :=
  ∃ (Z : Environment) (X : ℤ → ℤ) (h : ℤ) (i j : ℕ),
    sample D (Penalty.window Z h n) = B ∧ i ≤ j ∧ j ≤ n ∧
    Paid D Z X (h+i) (j-i) ∧ X (h+i) ∈ S ∧ X (h+j) ∈ U ∧
    travel Λ Z X (h+i) (j-i) = q

def weight (Λ : ℕ) (z : ℝ) (S U : Set ℤ) (B : Bits D n) :=
  ⨆ q : ℝ, ⨆ _ : MoveCost Λ S U B q, factor (-(z*q))

theorem paid_weight {S U : Set ℤ} (hij : i ≤ j) (hj : j ≤ n)
    (hp : Paid D Z X (h+i) (j-i)) (hx : X (h+i) ∈ S) (hy : X (h+j) ∈ U)
    (Λ : ℕ) (z : ℝ) :
    factor (-(z*travel Λ Z X (h+i) (j-i))) ≤
      weight Λ z S U (sample D (Penalty.window Z h n)) :=
  le_iSup_of_le _ (le_iSup_of_le ⟨Z,X,h,i,j,rfl,hij,hj,hp,hx,hy,rfl⟩ le_rfl)

end
end KPZ.RoadLower
