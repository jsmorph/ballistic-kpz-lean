module

public import KPZ.Junction.Boxes

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

def past (T : ℕ) (z : Point) : Point := (z.1-T,z.2)
def future (T : ℕ) (z : Point) : Point := (z.1+T,z.2)

theorem past_add (T : ℕ) (z b : Point) : past T (z+b) = past T z + b := by
  ext <;> simp [past]
  omega

theorem future_add (T : ℕ) (z b : Point) : future T (z+b) = future T z + b := by
  ext <;> simp [future,add_right_comm z.1]

theorem past_near (T : ℕ) (z : Point) : Lattice.distance z (past T z) ≤ T := by
  simp [Lattice.distance,past]

theorem future_near (T : ℕ) (z : Point) : Lattice.distance z (future T z) ≤ T := by
  simp [Lattice.distance,future]

def savingRadius (P T : ℕ) := 2*T + nodeRadius P

theorem physical_bound {Λ : ℕ} {z : Environment} {a b : Vertex} {q : ℝ} {p : List Vertex}
    (h : Walk Λ z a b q p) :
    |charge Λ a b q| ≤ ((b.height:ℝ)-a.height)*(|v Λ*(tau Λ:ℝ)|+Λ+1) := by
  have ht : 0 ≤ (b.height:ℝ)-a.height := sub_nonneg.mpr (Int.cast_le.mpr h.time)
  apply (abs_sub _ _).trans
  rw [show v Λ * duration Λ a b = ((b.height:ℝ)-a.height)*(v Λ*(tau Λ:ℝ))/2 by
    unfold duration; ring,abs_div,abs_mul,abs_of_nonneg ht,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [h.pay_bound,mul_nonneg ht (abs_nonneg (v Λ*(tau Λ:ℝ)))]

namespace Setup

variable (c : Setup)

def saving (P T : ℕ) (z : Point) (ω : Inputs) :=
  c.savingAt (c.square z (2*T)) (c.junction P (past T z) ω) (c.junction P (future T z) ω) ω

theorem saving_nonneg (P T : ℕ) (z : Point) (ω : Inputs) : 0 ≤ c.saving P T z ω :=
  c.savingAt_nonneg _ _ _ _

theorem saving_measurable (P T : ℕ) (z : Point) : Measurable (c.saving P T z) :=
  c.savingAt_measurable (c.square z (2*T)) (A := c.junction P (past T z))
    (B := c.junction P (future T z)) (c.node_measurable _ _) (c.node_measurable _ _)
    (c.nodeValue_measurable _ _) (c.nodeValue_measurable _ _)

theorem saving_translate (P T : ℕ) (z b : Point) (ω : Inputs) :
    c.saving P T (z+b) ω = c.saving P T z (shift (c.base b) ω) := by
  rw [saving,saving,past_add,future_add,c.junction_translate,c.junction_translate]
  exact c.savingAt_shift _ _ _ _ (c.square_shift _ _ _)

theorem saving_reflect (P T : ℕ) (z : Point) (ω : Inputs) :
    c.saving P T (mirror z) (flip ω) = c.saving P T z ω := by
  rw [saving,saving,show past T (mirror z) = mirror (past T z) by rfl,
    show future T (mirror z) = mirror (future T z) by rfl,c.junction_reflect,c.junction_reflect]
  exact c.savingAt_reflect _ _ _ (c.square_reflect _ _)

theorem junction_uses (P : ℕ) (z : Point) :
    Uses (box c.f (c.base z) (nodeRadius P)) (c.junction P z) := by
  intro ω η he
  rw [junction,junction,c.node_uses _ _ ω η he,c.nodeValue_uses _ _ ω η he]

theorem saving_uses (P T : ℕ) (z : Point) :
    Uses (box c.f (c.base z) (savingRadius P T)) (c.saving P T z) := by
  intro ω η he
  have hu (y : Point) (hy : Lattice.distance z y ≤ T) :
      c.junction P y ω = c.junction P y η :=
    c.junction_uses _ _ _ _ (fun _ hp => he _ (box_mono c.drift.le
      (by unfold savingRadius; omega : T+nodeRadius P ≤ savingRadius P T)
      (box_add (c.base_near.mpr hy) hp)))
  rw [saving,saving,hu _ (past_near _ _),hu _ (future_near _ _)]
  exact savingAt_congr fun u hu => he _ (box_mono c.drift.le
    (Nat.le_add_right (2*T) (nodeRadius P)) (square_cell hu))

theorem saving_range (P T : ℕ) :
    Lattice.RangeBound (inputs c.Λ) (c.saving P T) (2*savingRadius P T) :=
  c.field_range (c.saving_uses P T) (c.saving_measurable P T)

theorem cost_bounded (R : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ P z x y ω q p,
      c.Follows ω (c.junction P x ω) (c.junction P y ω) q p →
      (∀ v ∈ c.node P x ω::p, v ∈ c.square z R) → |q| ≤ D := by
  obtain ⟨M,hM⟩ := c.nodeValue_bounded
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 default)
  let D := 4*(R:ℝ)*c.f.layers*(|v c.Λ*(tau c.Λ:ℝ)|+c.Λ+1)
  have hd : 0 ≤ D := by unfold D; positivity
  have hp := c.positive
  refine ⟨D/c.β+M+M,by positivity,?_⟩
  rintro P z x y ω q p ⟨r,hr,rfl⟩ hv
  have h₁ := (hv _ List.mem_cons_self).1
  have h₂ := (hv _ hr.last).1
  have ht : (c.node P y ω).height-(c.node P x ω).height ≤ 4*(R:ℤ)*c.f.layers := by
    rw [abs_le] at h₁ h₂
    simp only [junction,mul_assoc] at h₁ h₂ ⊢
    omega
  have ht' : ((c.node P y ω).height:ℝ)-(c.node P x ω).height ≤ 4*(R:ℝ)*c.f.layers := by
    exact_mod_cast ht
  have hc : |charge c.Λ (c.node P x ω) (c.node P y ω) r| ≤ D :=
    (physical_bound hr).trans (mul_le_mul_of_nonneg_right ht' (by positivity))
  rw [cost,corrected]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (hM _ _ _)
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos hp]
  exact add_le_add (div_le_div_of_nonneg_right hc hp.le) (hM _ _ _)

theorem saving_bounded (T : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ P z ω, c.saving P T z ω ≤ D := by
  obtain ⟨D,hD,hd⟩ := c.cost_bounded (2*T)
  refine ⟨D,hD,fun P z ω => savingAt_le hD fun q p hq hp => ?_⟩
  exact (neg_le_abs _).trans (hd P z _ _ ω q p hq hp)

theorem saving_integrable (P T : ℕ) (z : Point) : Integrable (c.saving P T z) (inputs c.Λ) := by
  obtain ⟨D,_,hd⟩ := c.saving_bounded T
  exact (integrable_const D).mono_nonneg (c.saving_measurable P T z).aestronglyMeasurable
    (ae_of_all _ (c.saving_nonneg P T z)) (ae_of_all _ (hd P z))

end Setup

end
end KPZ.Junction
