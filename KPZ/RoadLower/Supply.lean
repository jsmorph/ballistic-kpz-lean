module

public import KPZ.RoadLower.Opportunities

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


variable {K L M : ℝ}

variable {J t₀ : ℕ} {ρ A W : ℝ}

def layersAt (i Λ : ℕ) := Dyad.duration i * Λ^10

structure Supply (α ρ L M p : ℝ) (i J Λ : ℕ) : Prop where
  arm : ∀ (h x y : ℤ) (D : Box), KPZ.window x ⌈L*Dyad.radius α i⌉₊ ⊆ D →
    |(y:ℝ)-x| ≤ ρ*Dyad.radius α i →
    p ≤ (inputs Λ).real (BoundedLeg Λ D h (layersAt i Λ) x y
      (M*amplitude α i) (M*amplitude α i))
  saving : ∀ (h x : ℤ) (D : Box), KPZ.window x ⌈L*Dyad.radius α i⌉₊ ⊆ D →
    p ≤ (inputs Λ).real (BoundedLeg Λ D h (layersAt (i+J) Λ) x x
      (-(amplitude α i)/2) (M*amplitude α i))

theorem supply (A : Setup α) :
    ∃ (J : ℕ) (L M p : ℝ), 1 ≤ L ∧ 1 ≤ M ∧ 0 < p ∧
      ∀ᶠ i : ℕ in atTop, Touch α i → ∀ Λ, Fine (i+J) Λ → Supply α A.ρ L M p i J Λ := by
  obtain ⟨J,p,hp,hs⟩ := A.return_saving
  have hd := A.D_pos
  obtain ⟨L,M,hL,hM,hm⟩ := bounded A (by norm_num : (0:ℝ)<1/2)
    (by positivity : 0 < 2*A.D)
  obtain ⟨L',M',hL',hM',hm'⟩ := bounded A hp zero_lt_one
  let L₀ := max L (L'*2^J)
  let M₀ := max M (max (2*A.D+1) (M'*2^J))
  have hM₀ : M ≤ M₀ := le_max_left _ _
  have hM₁ : 2*A.D+1 ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hM₂ : M'*2^J ≤ M₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hL₀ : L ≤ L₀ := le_max_left _ _
  have hL₁ : L'*2^J ≤ L₀ := le_max_right _ _
  have ht : Tendsto (fun i => i+J) atTop atTop := tendsto_add_atTop_nat J
  refine ⟨J,L₀,M₀,min (1/2/4) (p/4),hL.trans hL₀,hM.trans hM₀,by positivity,?_⟩
  filter_upwards [hm,ht.eventually hm',A.cost zero_lt_one,hs,
    (amplitude_large A.alpha).eventually_ge_atTop 2] with i hm hm' h hs ha hi Λ hΛ
  have ha' := amplitude_pos α i
  have hw := Dyad.radius_pos α i
  let R := ⌈L₀*Dyad.radius α i⌉₊
  have hr : L₀*Dyad.radius α i ≤ R := Nat.le_ceil _
  have hα : α ≤ 1 := A.half.trans (by norm_num)
  constructor
  · intro t x y D hD hy
    have hy' : |((y-x:ℤ):ℝ)| ≤ A.ρ*Dyad.radius α i := by simpa using hy
    have hc := h (Dyad.duration i) (by simp) le_rfl 0 (y-x)
      (by simpa [Dyad.radius,mul_assoc] using hy')
    have hu := hm Λ (hΛ.mono (Nat.le_add_right i J)) R
      ((mul_le_mul_of_nonneg_right hL₀ hw.le).trans hr) _
      (hy'.trans (mul_le_of_le_one_left hw.le A.rho_le)) _ le_rfl hc
    have hh := shift_prob t x hD hu
    rw [add_sub_cancel] at hh
    refine (min_le_left _ _).trans (hh.trans (measureReal_mono
      (leg_mono (Finset.Subset.refl _) ?_ (mul_le_mul_of_nonneg_right hM₀ ha'.le)) (measure_ne_top _ _)))
    linarith only [mul_le_mul_of_nonneg_right hM₁ ha'.le,ha]
  intro h x D hD
  have hw' : L'*Dyad.radius α (i+J) ≤ R := by
    apply le_trans _ hr
    rw [Dyad.radius,pow_add,Dyad.radius]
    calc
      _ ≤ L'*2^J*(2^i * angle α i) := by
        have he := angle_anti hα (Nat.le_add_right i J)
        linarith only [mul_le_mul_of_nonneg_left he
          (by have := zero_le_one.trans hL'; positivity : (0:ℝ) ≤ L'*2^J*2^i)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hL₁ hw.le
  have hh : Near α i := by
    unfold Near
    rw [show amplitude α i = beta (2^i) from hi] at ha ⊢
    linarith
  have hu := hm' Λ hΛ R hw' 0 (by simpa using (Dyad.radius_pos α (i+J)).le) _
    (show -amplitude α i ≤ 1 * amplitude α (i+J) by linarith [amplitude_pos α (i+J)]) (hs hh)
  have ht' := shift_prob h x hD hu
  rw [add_zero] at ht'
  refine (min_le_right _ _).trans (ht'.trans (measureReal_mono
    (leg_mono (Finset.Subset.refl _) (by linarith only [ha]) ?_) (measure_ne_top _ _)))
  have hm₁ : amplitude α (i+J) ≤ 2^J*amplitude α i := by
    have h₁ := price_anti hα (Nat.le_add_right i J)
    rw [Contact.price,Contact.price,pow_add,div_le_div_iff₀ (by positivity) (by positivity)] at h₁
    exact le_of_mul_le_mul_left (by linarith only [h₁]) (by positivity : (0:ℝ)<2^i)
  linarith only [mul_le_mul_of_nonneg_left hm₁ (zero_le_one.trans hM'),
    mul_le_mul_of_nonneg_right hM₂ ha'.le]

theorem repeat_prob (hp : 0 ≤ p) (hb : 0 ≤ b) (h : ℤ) (X : ℕ → ℤ)
    (hc : ∀ j < n, p ≤ (inputs Λ).real
      (BoundedLeg Λ D (h+↑(j*m:ℕ)) m (X j) (X (j+1)) a b)) :
    p^n ≤ (inputs Λ).real (BoundedLeg Λ D h (n*m) (X 0) (X n) (n*a) (n*b)) := by
  induction n with
  | zero =>
    have he : BoundedLeg Λ D h 0 (X 0) (X 0) 0 0 = Set.univ := by
      refine Set.eq_univ_of_forall fun ω => ⟨fun _ => X 0,?_,rfl,rfl,?_,?_⟩
      · intro i hi hi'
        omega
      · simp
      intro i j hi hj
      simp [segment,show i=0 by omega,show j=0 by omega]
    simp [he]
  | succ n ih =>
    have h' := join_prob (by positivity) hb (pow_nonneg hp n)
      (ih (fun i hi => hc i (by omega))) (hc n (by omega))
    simpa only [pow_succ,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul] using h'

end
end KPZ.RoadLower
