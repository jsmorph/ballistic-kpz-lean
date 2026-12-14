module

public import KPZ.Access.Offsets

@[expose] public section

namespace KPZ.Access

open MeasureTheory Set Penalty Road Local Junction Filter
open scoped Classical
noncomputable section

variable {c : Setup} {J P B L N : ℕ} {ω : Inputs} {z x y : Point} {H p : ℝ}

open Activation Trials Tests

variable {t R r : ℕ} {j : ℤ} {l a b d : Marked} {ξ : Inputs}
  {u q : ℝ} {w : List Vertex} {X : ℤ → ℤ}

variable {i m n T : ℕ} {k e : ℤ}
variable {F : ℕ → ℝ} {A : ℝ}

variable {S V : Set Point} {η : Inputs} {D : Inputs → ℝ}
variable {E : Ends} {g : ℝ}
variable {Q M d₀ : ℕ} {v ε : ℝ}

open KPZ.Lattice

theorem place_injective (c : Setup) (X : ℤ → ℤ) (T B : ℕ) :
    Function.Injective (place c X T B) :=
  fun _ _ h => Int.ofNat_injective (congrArg Prod.fst h)

theorem place_step (c : Setup) (X : ℤ → ℤ) (hb : 0 < B) (T i : ℕ) :
    step (place c X T B i) (place c X T B (i+1))*B + Panels.variation c X (i*T) ≤
      2*B + Panels.variation c X ((i+1)*T) := by
  have hx := Panels.div_diff (Panels.atRow c X ((i+1)*T)) (Panels.atRow c X (i*T)) hb
  have hy := Panels.at_range (c := c) (X := X)
    (a := i*T) (b := (i+1)*T) (Nat.mul_le_mul_right _ (Nat.le_succ i))
  simp only [step,place,bin,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
    Int.natAbs_one,Nat.add_mul,one_mul] at hx hy ⊢
  omega

theorem place_cost (c : Setup) (X : ℤ → ℤ) (hb : 0 < B) (T n : ℕ) :
    (step 0 (place c X T B 0) + ∑ i ∈ Finset.range n,
      step (place c X T B i) (place c X T B (i+1)))*B ≤
      (Panels.atRow c X 0).natAbs + B + 2*(n*B) + Panels.variation c X (n*T) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,add_zero,Nat.zero_mul]
    have h : step 0 (place c X T B 0)*B ≤ (Panels.atRow c X 0).natAbs+B := by
      simpa [step,place,bin] using Panels.div_diff (Panels.atRow c X 0) 0 hb
    omega
  | succ n ih =>
    rw [Finset.sum_range_succ,← Nat.add_assoc,Nat.add_mul]
    have := place_step c X hb T n
    rw [show 2*(n.succ*B) = 2*(n*B) + 2*B by rw [Nat.succ_mul n B,Nat.mul_add]]
    omega

theorem place_tour (hb : 0 < B) (hT : B ≤ T) (hx : (Panels.atRow c X 0).natAbs ≤ N)
    (hv : Panels.variation c X N ≤ d₀*N) :
    Tour 0 (Panels.gridLength d₀ N B) ((Finset.range (N/T)).image (place c X T B)) := by
  have hh := Nat.div_mul_le_self N T
  have he := ((Panels.variation_mono c X).monotone hh).trans hv
  apply (Panels.visit_grid _ _).mono
  apply le_of_mul_le_mul_right _ hb
  apply (place_cost _ _ hb _ _).trans
  have hm : N < (N/B+1)*B := by rw [mul_comm]; exact Nat.lt_mul_div_succ N hb
  have h₁ : B ≤ (N/B+1)*B := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h₂ := (Nat.mul_le_mul_left (N/T) hT).trans hh
  unfold Panels.gridLength
  rw [Nat.mul_assoc,Nat.add_mul]
  have hd := Nat.mul_le_mul_left d₀ hm.le
  omega


theorem lost_budget {Λ : ℕ} {Y : Point → Set Inputs}
    (hY : ∀ z, Event (frameBox c T B R Q z) (Y z))
    (hp : ∀ z, (inputs Λ).real (Y z) ≤ p)
    (hb : 0 < B) (hT : B ≤ T) (ht : T ≤ Q*B) (hε : 0 < ε)
    (he : 48*((↑(2*padding R Q:ℕ):ℝ)+1)^2*Real.sqrt p ≤ ε/2) (d₀ : ℕ) :
    Panels.OnEvents (inputs Λ) (fun N ω => ∀ X, (Panels.atRow c X 0).natAbs ≤ N →
      Panels.variation c X N ≤ d₀*N →
      T*∑ i ∈ Finset.range (N/T), ind (Y (place c X T B i)) ω ≤ ε*(Q*(2*(d₀+6)))*N) := by
  let Z (z : Point) (ω : Inputs) := ω ∈ Y z
  have hm (z) : MeasurableSet {ω | Z z ω} := (hY z).meas
  have hr := Panels.bit_range hm (fun z => (hY z).uses) (fun _ _ => separated c hb hT) Λ
  have hy := Panels.bit_tours hm hr hp hε he
  apply (hy.reindex (Panels.grid_tendsto d₀ hb)).eventual_mono
  filter_upwards [eventually_ge_atTop B] with N hN
  intro ω hω X hx hv
  have hz := hω _ (place_tour hb hT hx hv)
  rw [Finset.sum_image (place_injective _ _ _ _).injOn] at hz
  have hl : ((Panels.gridLength d₀ N B:ℝ)+1)*T ≤ Q*(2*(d₀+6))*N := by
    exact_mod_cast (show (Panels.gridLength d₀ N B+1)*T ≤ Q*(2*(d₀+6))*N from
      (Nat.mul_le_mul_left _ ht).trans (by
        rw [mul_left_comm, mul_assoc Q (2*(d₀+6))]
        exact Nat.mul_le_mul_left _ (Panels.gridLength_bound hN _)))
  apply (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg T)).trans
  linarith only [mul_le_mul_of_nonneg_left hl hε.le]

theorem missed_bound (R Q d₀ : ℕ) (hq : 0 < Q) (hε : 0 < ε) :
    ∃ p > (0:ℝ), ∀ (c : Setup) (P T B t r : ℕ) (v u H : ℝ),
    nodeRadius P ≤ B → B ≤ T → T ≤ Q*B → t ≤ T → v ≤ R →
    (∀ z, (inputs c.Λ).real (costly c P B H z) ≤ p) →
    (∀ j : ℤ, |(j:ℝ)| ≤ v*t → (inputs c.Λ).real (failure c P t R r j u) ≤ p) →
    Panels.OnEvents (inputs c.Λ) (fun N ω => ∀ X, (Panels.atRow c X 0).natAbs ≤ N →
      Panels.variation c X N ≤ d₀*N →
      T*∑ i ∈ Finset.range (N/T), ind (missed c P T B t R r Q v u H (place c X T B i)) ω ≤
        ε*N) := by
  let a := (Q:ℝ)*(2*(d₀+6))
  let b := 48*((↑(2*padding R Q:ℕ):ℝ)+1)^2
  let g := ε/a/2/b
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hg : 0 < g := by unfold g; positivity
  let p := g^2/(3*(2*(R:ℝ)*Q+1))
  have hp : 0 < p := by unfold p; positivity
  refine ⟨p,hp,?_⟩
  intro c P T B t r v u H hB hT ht h₀ hv h₁ h₂
  have he : b*Real.sqrt ((2*(R:ℝ)*Q+1)*(3*p)) ≤ ε/a/2 := by
    rw [show (2*(R:ℝ)*Q+1)*(3*p) = g^2 by unfold p; field_simp,Real.sqrt_sq hg.le]
    exact (mul_div_cancel₀ _ hb.ne').le
  have h := lost_budget (missed_event c hB ht h₀ hv r u H) (missed_prob h₁ h₂ Q T)
    (by unfold nodeRadius Junction.radius at hB; omega) hT ht (div_pos hε ha) he d₀
  rwa [show ε/a*(Q*(2*(d₀+6))) = ε from div_mul_cancel₀ _ ha.ne'] at h

end
end KPZ.Access
