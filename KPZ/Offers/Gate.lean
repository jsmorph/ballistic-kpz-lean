module

public import KPZ.Offers.Weighted
public import KPZ.Encounter.Cut

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open Usable

def Active (e : Prices) (B : Box) (z : ℤ) (R : ℕ) (r : History) : Prop :=
  e.maximum (KPZ.restrict (B \ window z (2*R)) r) < e.maximum r

def Gate (e : Prices) (B : Box) (t : ℝ≥0) (n : ℕ) (z : ℤ) (R : ℕ) (r : History) : Prop :=
  e.maximum r ≤ e.maximum (KPZ.restrict (B \ window z (2*R)) r) + beta t/2 ∧
  ∃ x w, Path r x w ∧ (∃ p, e.pay x (endpoint x w) p ∧ e.maximum r ≤ p+score w+beta t/2) ∧
    inside (window z R) x w ∧ (n:ℝ)*(speed*t-beta t) ≤ score w

def Single (L m : ℕ) (C : ℝ) : Prop :=
  ∀ {B : Box} {t : ℝ≥0} {n R : ℕ} {D p X : ℝ} {z : ℤ},
    0 < t → 0 ≤ D → 0 < p → 0 < n → 0 < X → X^2 ≤ n →
    (n:ℝ)*(2*(R/(cellSize t:ℝ))+5) ≤ ((n:ℝ)/X^2)^2 →
    (L+1)*cellSize t ≤ R → window z (2*R) ⊆ B → Available t D p L →
    (∀ a, (layers t n).real {r | ¬ Many t D a r} ≤ exp (-(n:ℝ))) →
    ∀ e : Prices, (Ramp.law B t n).real {r | Gate e B t n z R (joined r)} ≤
      (2*(R/(cellSize t:ℝ))+5)*exp (-(n:ℝ)) + 4/(p*X)*
        ((Ramp.law B t n).real {r | Active e B z R (joined r)} + C/X^(2*m))

theorem single (L : ℕ) (hm : 1 ≤ m) : ∃ C : ℝ, 0 < C ∧ Single L m C := by
  obtain ⟨C,hC,h⟩ := weighted (show 1 ≤ 4*(L:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) L]) hm
  refine ⟨C,hC,?_⟩
  intro B t n R D p X z ht hD hp hn hX hx hG hR hB hf hu e
  let E := B \ window z (2*R)
  let G := Ramp.tests t n z R
  let P : Fin n × ℤ → Probe n := test t D L
  have hs : ∀ i ∈ G, (P i).region ⊆ B := fun _ hi => (contained ht hR D hi).trans hB
  have hd : ∀ i ∈ G, Disjoint (P i).region E := by
    intro i hi
    exact Finset.disjoint_left.mpr fun x hx hx' =>
      (Finset.mem_sdiff.mp hx').2 (contained ht hR D hi hx)
  have hc : (G.card:ℝ) ≤ ((n:ℝ)/X^2)^2 := by
    simp only [G,Ramp.tests,Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (grid_card ht z R) (Nat.cast_nonneg _)).trans hG
  have ha := h _ B t n G P (fun i => e.opportunity E (beta t) (P i))
    _ p X e.full (e.deleted E) hn (beta_pos t) hp hX hx hc (overlap ht L D G) hs
    (fun i _ => hf (center t i.2)) (fun i hi => e.panel (hs i hi) Finset.sdiff_subset
      (hd i hi) (beta_pos t) (hp.trans_le (hf _)) (forcing_mono _ _ _)) (e.lower E)
  have h₀ : (Ramp.law B t n).real {r | ¬∀ a ∈ Ramp.grid t z R, ManySteps t D a r} ≤
      (2*(R/(cellSize t:ℝ))+5)*exp (-(n:ℝ)) := by
    simp only [not_forall,Set.ofPred_exists]
    apply le_trans (measureReal_biUnion_finset_le _ _)
    apply le_trans (Finset.sum_le_sum (fun a _ => (many_steps B n t D a).trans (hu a)))
    rw [Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact grid_card ht z R
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add h₀ ha))
  refine measureReal_mono ?_
  rintro r ⟨hl,x,w,hp,he,hw,hs⟩
  refine or_iff_not_imp_left.mpr fun h' => ?_
  have h' : ∀ a ∈ Ramp.grid t z R, ManySteps t D a r := of_not_not h'
  exact Prices.frequent ht hD (x := x) (w := w) ⟨hp,he⟩ hl hw hs
    (h' _ (Finset.mem_image_of_mem _ ((visits.start _ _).mem hw))) L

end
end KPZ.Offers
