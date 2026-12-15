module

public import KPZ.Offers.Condition

@[expose] public section

namespace KPZ.Offers

open MeasureTheory Filter Set Topology Real
open scoped NNReal ENNReal
open Calibration Fields Intervals Response Response.Ramp Response.Exposure
noncomputable section

variable {t S N a : ℝ≥0} {x y z : ℤ} {n m R L : ℕ} {A C D K M p q u v : ℝ} {B : Box}

open Diameter

def shifted (J : Prizes) (τ : ℝ) : Prices where
  pay x _ p := ∃ i ∈ J.indices, x = J.site i ∧ p = J.reward i - τ
  bounded := by
    refine ⟨max 0 (Encounter.topReward J - τ),le_max_left _ _,?_⟩
    rintro _ _ _ ⟨i,hi,_,rfl⟩
    exact le_max_of_le_right (sub_le_sub_right (Finset.le_sup' J.reward hi) _)

def middle (J : Prizes) (τ : ℝ) (r : Triple) := (shifted J τ).sub r.1 r.2.2

def testEvent (J : Prizes) (τ : ℝ) (B : Box) (t : ℝ≥0) (n : ℕ) (z : ℤ) (R : ℕ) :=
  {r : Triple | Gate (middle J τ r) B t n z R r.2.1}

def activeEvent (J : Prizes) (τ : ℝ) (B : Box) (z : ℤ) (R : ℕ) :=
  {r : Triple | Active (middle J τ r) B z R r.2.1}

def loss (t : ℝ≥0) (n R : ℕ) (m : ℕ) (C p X : ℝ) :=
  (2*(R/(cellSize t:ℝ))+5)*exp (-(n:ℝ)) + 4/(p*X)*(C/X^(2*m))

open Usable

structure Panels (t : ℝ≥0) (n R m : ℕ) (C p X : ℝ) : Prop where
  time : 0 < t
  count : 0 < n
  prob : 0 < p
  scale : 0 < X
  bound : 0 < C
  tests : X^2 ≤ n
  size : (n:ℝ)*(2*(R/(cellSize t:ℝ))+5) ≤ ((n:ℝ)/X^2)^2
  resources : ∃ D L, 0 ≤ D ∧ Single L m C ∧ (L+1)*cellSize t ≤ R ∧ Available t D p L ∧
    ∀ a, (layers t n).real {r | ¬ Many t D a r} ≤ exp (-(n:ℝ))

variable {X : ℝ}

theorem cylinder (J : Prizes) (τ : ℝ) (h : Panels t n R m C p X)
    (ha : 0 < a) (hN : a+S ≤ N) (hS : S = n*t) (hB : window z (2*R) ⊆ B) :
    process.real (three B a (a+S) N ⁻¹' testEvent J τ B t n z R) ≤
    loss t n R m C p X + 4/(p*X) *
      process.real (three B a (a+S) N ⁻¹' activeEvent J τ B z R) := by
  obtain ⟨ht,hn,hp,hX,hC,hx,hG,D,L,hD,hs,hR,hf,hu⟩ := h
  have hab : a < a+S := lt_add_of_pos_right _ (by rw [hS]; positivity)
  have hμ := three_histories ha hab hN B
  rw [hμ.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    hμ.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    add_tsub_cancel_left,hS]
  apply three_weighted _ _ _ _ (by unfold loss; positivity) (by positivity)
  intro x y
  rw [← (joined_law B t n).measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    ← (joined_law B t n).measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply (hs ht hD hp hn hX hx hG hR hB hf hu ((shifted J τ).sub x y)).trans
  unfold loss
  rw [mul_add,add_comm (4/(p*X)*_),← add_assoc]
  exact le_rfl

end
end KPZ.Offers
