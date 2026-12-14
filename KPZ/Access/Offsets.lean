module

public import KPZ.Access.Range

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

def choices (B t R Q : ℕ) (v : ℝ) :=
  (Finset.Icc (-((R*Q:ℕ):ℤ)) ((R*Q:ℕ):ℤ)).filter (fun k : ℤ => |(k:ℝ)*B| ≤ v*t)

theorem choices_card (B t R Q : ℕ) (v : ℝ) : (choices B t R Q v).card ≤ 2*R*Q+1 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Int.card_Icc,mul_assoc]
  omega

theorem scaled_le (hv : v ≤ R) (hj : |(k:ℝ)*B| ≤ v*t) :
    |k*(B:ℤ)| ≤ (R:ℤ)*t := by
  exact_mod_cast hj.trans (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) t))

theorem choice_bound (hv : v ≤ R) (hk : k ∈ choices B t R Q v) :
    |k*(B:ℤ)| ≤ (R:ℤ)*t :=
  scaled_le hv (Finset.mem_filter.mp hk).2

theorem mem_choices (hv : v ≤ R) (ht : t ≤ Q*B) (hb : 0 < B)
    (hj : |(k:ℝ)*B| ≤ v*t) : k ∈ choices B t R Q v := by
  have h := scaled_le hv hj
  rw [abs_mul,Int.abs_natCast] at h
  have h' : |k| * (B:ℤ) ≤ ((R*Q:ℕ):ℤ)*B := h.trans (by
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity))
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    (abs_le.mp (le_of_mul_le_mul_right h' (Int.natCast_pos.mpr hb))),hj⟩

theorem offset_bound (hb : 0 < B) (c : Setup) (X : ℤ → ℤ) (T i : ℕ) :
    |(offset c X T B i:ℝ)*B| ≤ Trace.displacement c X T i + B := by
  have h := Panels.div_diff (Panels.atRow c X ((i+1)*T)) (Panels.atRow c X (i*T)) hb
  rw [abs_mul,Nat.abs_cast]
  unfold offset bin Trace.displacement
  have h' := Int.ofNat_le.mpr h
  simp only [Nat.cast_mul,Nat.cast_add,Int.natCast_natAbs] at h'
  exact_mod_cast h'

theorem slow_choice {b₀ : ℝ} (hv : v ≤ R) (ht : t ≤ Q*B) (hb : 0 < B)
    (hg : b₀*T+B ≤ v*t) (hi : i ∈ Trace.slow c X b₀ N T) :
    offset c X T B i ∈ choices B t R Q v :=
  mem_choices hv ht hb ((offset_bound hb c X T i).trans
    ((add_le_add_left (Finset.mem_filter.mp hi).2 _).trans hg))

def missed (c : Setup) (P T B t R r Q : ℕ) (v u H : ℝ) (z : Point) :=
  ⋃ k ∈ choices B t R Q v, failureAt c P T B t R r u H z k

theorem missed_event (c : Setup) (hB : nodeRadius P ≤ B)
    (hT : T ≤ Q*B) (ht : t ≤ T) (hv : v ≤ R)
    (r : ℕ) (u H : ℝ) (z : Point) :
    Event (frameBox c T B R Q z) (missed c P T B t R r Q v u H z) := by
  have h (k) (hk : k ∈ choices B t R Q v) :=
    failure_event c hB hT ht (choice_bound hv hk) r u H z
  refine ⟨MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi => (h i hi).meas,?_⟩
  intro ω η he
  simp only [missed,mem_iUnion]
  exact propext (exists_congr fun k => exists_congr fun hk => Iff.of_eq ((h k hk).uses ω η he))

theorem missed_prob
    (h₁ : ∀ z, (inputs c.Λ).real (costly c P B H z) ≤ p)
    (h₂ : ∀ j : ℤ, |(j:ℝ)| ≤ v*t → (inputs c.Λ).real (failure c P t R r j u) ≤ p)
    (Q T : ℕ) (z : Point) :
    (inputs c.Λ).real (missed c P T B t R r Q v u H z) ≤ (2*R*Q+1)*(3*p) := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have h (k) (hk : k ∈ choices B t R Q v) :
      (inputs c.Λ).real (failureAt c P T B t R r u H z k) ≤ 3*p := by
    apply (measureReal_union_le _ _).trans
    rw [unlikely_prob]
    exact (add_le_add ((measureReal_union_le _ _).trans (add_le_add (h₁ _) (h₁ _)))
      (h₂ _ (by push_cast; exact (Finset.mem_filter.mp hk).2))).trans_eq (by ring)
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hp := measureReal_nonneg.trans (h₁ z)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast choices_card B t R Q v

end
end KPZ.Access
