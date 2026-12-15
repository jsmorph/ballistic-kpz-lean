module

public import KPZ.RoadLower.Events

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

variable {θ C : ℝ} {d e l₀ : ℤ}
open scoped Classical

open ProbabilityTheory
variable {ω η : Inputs}

variable {S U : Finset Point} {A B' : Set Inputs}

variable {Y : ℤ → ℤ}

theorem travel_congr (he : ∀ i, h ≤ i → i ≤ h+n → X i = Y i)
    (Λ : ℕ) (Z : Environment) : travel Λ Z X h n = travel Λ Z Y h n := by
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [he (h+i) (by omega) (by omega),he (h+i+1) (by omega) (by omega)]

theorem Paid.congr (hp : Paid D Z X h n) (he : ∀ i, h ≤ i → i ≤ h+n → X i = Y i) :
    Paid D Z Y h n := by
  intro i hi hi'
  rw [← he i hi hi'.le,← he (i+1) (by omega) (by omega)]
  exact hp i hi hi'

theorem segment_add (Λ : ℕ) (Z : Environment) (X : ℤ → ℤ) (h : ℤ)
    (hi : i ≤ k) (hj : k ≤ j) :
    segment Λ Z X h i j = segment Λ Z X h i k + segment Λ Z X h k j := by
  unfold segment
  rw [show j-i=(k-i)+(j-k) by omega,travel_add,show h+i+↑(k-i:ℕ) = h+k by omega]

theorem segment_shift (Λ : ℕ) (Z : Environment) (X : ℤ → ℤ) (h : ℤ)
    (hi : m ≤ i) (hj : i ≤ j) :
    segment Λ Z X h i j = segment Λ Z X (h+m) (i-m) (j-m) := by
  unfold segment
  rw [show h+m+↑(i-m:ℕ) = h+i by omega,show j-m-(i-m) = j-i by omega]

def splice (l : ℤ) (X Y : ℤ → ℤ) (i : ℤ) := if i ≤ l then X i else Y i

theorem splice_left (X Y : ℤ → ℤ) (hl : h ≤ l) : splice l X Y h = X h := ite_eq_left hl
theorem splice_right (he : X l = Y l) (hl : l ≤ h) : splice l X Y h = Y h := by
  rcases hl.eq_or_lt with rfl|h
  · exact (splice_left X Y le_rfl).trans he
  exact ite_eq_right h.not_ge

theorem leg_join (hb : 0 ≤ b) (hq : 0 ≤ q)
    (h₁ : ω ∈ BoundedLeg Λ D h m x y a b)
    (h₂ : ω ∈ BoundedLeg Λ D (h+m) n y z p q) :
    ω ∈ BoundedLeg Λ D h (m+n) x z (a+p) (b+q) := by
  obtain ⟨X,hX,hx,hy,ht,hb'⟩ := h₁
  obtain ⟨Y,hY,hy',hz,hu,hq'⟩ := h₂
  have he := hy.trans hy'.symm
  let G := splice (h+m) X Y
  have hl (i : ℤ) (hi : i ≤ h+m) : G i = X i := splice_left X Y hi
  have hr (i : ℤ) (hi : h+m ≤ i) : G i = Y i := splice_right he hi
  have hX' := hX.congr (fun i _ hi => (hl i hi).symm)
  have hY' := hY.congr (fun i hi _ => (hr i hi).symm)
  refine ⟨G,?_,(hl _ (by omega)).trans hx,?_,?_,?_⟩
  · intro i hi hi'
    rcases lt_or_ge i (h+m) with h₁|h₂
    · exact hX' i hi h₁
    exact hY' i h₂ (by omega)
  · rw [hr _ (by omega),Nat.cast_add,← add_assoc,hz]
  · rw [travel_add,travel_congr (fun i _ hi => hl i hi),
      travel_congr (h := h+m) (fun i hi _ => hr i hi)]
    exact add_le_add ht hu
  have hp₁ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) : segment Λ ω.1 G h i j ≤ b := by
    unfold segment
    rw [travel_congr (X := G) (Y := X) (fun u _ hu => hl u (by omega))]
    exact hb' _ _ hij hj
  have hp₂ (i j : ℕ) (hi : m ≤ i) (hij : i ≤ j) (hj : j ≤ m+n) :
      segment Λ ω.1 G h i j ≤ q := by
    rw [segment_shift _ _ _ _ hi hij]
    unfold segment
    rw [travel_congr (X := G) (Y := Y) (fun u hu _ => hr u (by omega))]
    exact hq' _ _ (by omega) (by omega)
  intro i j hij hj
  rcases le_or_gt j m with h'|h'
  · exact (hp₁ i j hij h').trans (le_add_of_nonneg_right hq)
  rcases le_or_gt m i with h''|h''
  · exact (hp₂ i j h'' hij hj).trans (le_add_of_nonneg_left hb)
  rw [segment_add _ _ _ _ h''.le h'.le]
  exact add_le_add (hp₁ _ _ h''.le le_rfl) (hp₂ _ _ le_rfl h'.le hj)

theorem join_prob (hb : 0 ≤ b) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (h₁ : c ≤ (inputs Λ).real (BoundedLeg Λ D h m x y a b))
    (h₂ : s ≤ (inputs Λ).real (BoundedLeg Λ D (h+m) n y z p q)) :
    c*s ≤ (inputs Λ).real (BoundedLeg Λ D h (m+n) x z (a+p) (b+q)) := by
  refine le_trans (mul_le_mul_of_nonneg_left h₂ hc) ?_
  refine le_trans (mul_le_mul_of_nonneg_right h₁ measureReal_nonneg) ?_
  rw [← (leg_rises _ _ _ _ _ _ _ _).independent (leg_rises _ _ _ _ _ _ _ _)
    (strip_disjoint le_rfl)]
  exact measureReal_mono fun _ h => leg_join hb hq h.1 h.2

theorem travel_translate (Λ : ℕ) (Z : Environment) (X : ℤ → ℤ) (h x l : ℤ) (n : ℕ) :
    travel Λ Z (fun i => X (i-h)+x) (h+l) n = travel Λ (translate (h,x) Z) X l n := by
  apply Finset.sum_congr rfl
  intro i _
  rw [stepCost_translate]
  dsimp only
  rw [show h+l+i+1-h=l+i+1 by omega,show h+l+i-h=l+i by omega,show h+l+i=l+i+h by omega]

theorem shift_prob (h : ℤ) (x : ℤ) (he : KPZ.window x R ⊆ D)
    (hc : c ≤ (inputs Λ).real (BoundedLeg Λ (KPZ.window 0 R) 0 n 0 y a b)) :
    c ≤ (inputs Λ).real (BoundedLeg Λ D h n x (x+y) a b) := by
  rw [← (shift_law Λ (h,x)).measureReal_preimage (leg_rises _ _ _ _ _ _ _ _).measurable.nullMeasurableSet] at hc
  refine hc.trans (measureReal_mono ?_)
  rintro ω ⟨X,hX,hx,hy,ht,hq⟩
  simp only [zero_add] at hy
  refine ⟨fun i => X (i-h)+x,?_,by simp [hx],by simp [hy,add_comm],?_,?_⟩
  · intro i hi hi'
    obtain ⟨h₁,h₂,h₃⟩ := hX (i-h) (by omega) (by omega)
    simp only [show i+1-h=i-h+1 by omega,add_sub_add_right_eq_sub,add_left_inj]
    refine ⟨he (mem_window.mpr ?_),h₂,?_⟩
    · simpa using mem_window.mp h₁
    change ω.1 (i-h+h) (X (i-h)+x) = true ∨ _ at h₃
    rwa [sub_add_cancel] at h₃
  · simpa only [add_zero] using (travel_translate Λ ω.1 X h x 0 n).trans_le ht
  intro i j hij hj
  unfold segment
  rw [travel_translate]
  have hv := hq _ _ hij hj
  rw [segment,zero_add] at hv
  exact hv

end
end KPZ.RoadLower
