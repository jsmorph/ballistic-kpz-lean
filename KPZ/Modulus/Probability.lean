module

public import KPZ.Modulus.Depth
public import KPZ.Drift.ZoomEvents

@[expose] public section

namespace KPZ.Modulus

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set

variable {F : Passage} {ν : FieldLaw} {τ σ : Time}
  {a b c d e f g p q r s t u v x x' y y' z α β ε η : ℝ}
  {A B C D H K L M N Q R T U X Y Z : ℝ} {i j n m : ℕ}

theorem regular (hs : ∀ s : ℝ, ∀ τ : Time, ∀ u : ℝ, 1 ≤ u →
    Except (ν : Measure Passage) (C*exp (-u)) (fun F => Shape C p u F s τ))
    (hC : 0 ≤ C) (s : ℝ) (τ : Time) (hu : 1 ≤ u) (n : ℕ) :
    Except (ν : Measure Passage) (2*C*exp (-u)) (fun F => Regular C p (u+n) F s τ n) := by
  have hu' : 1 ≤ u+n := le_add_of_le_of_nonneg hu (Nat.cast_nonneg _)
  have he := all_except (S := Finset.range (n+1)) (fun i _ =>
    (hs s (cut τ i) _ hu').and (hs (s+(left (cut τ i)).val) (right (cut τ i)) _ hu'))
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one] at he
  apply Except.mono (he.imp (fun _ h i hi => h i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))
  apply le_trans (mul_le_mul_of_nonneg_right (add_one_le_exp (n:ℝ)) (by positivity))
  rw [neg_add,exp_add,exp_neg (n:ℝ)]
  have hn : exp (n:ℝ) ≠ 0 := (exp_pos _).ne'
  exact le_of_eq (by field_simp; ring)

def First (s t : ℝ) (hst : s < t) (M d B : ℝ) (F : Passage) : Prop :=
  ∀ x x' y : ℝ, |x| ≤ M → |x'| ≤ M → |y| ≤ M → |x-x'| ≤ d →
    |fieldAt F s t hst x y - fieldAt F s t hst x' y| ≤ B

theorem first_at (hl : Laws.Limit ν) (hs : QuadraticShape ν) (σ τ : Time) :
    ∃ C p : ℝ, 1 ≤ C ∧ 1 ≤ p ∧
      ∀ s t : ℝ, ∀ hst : s < t, σ.val ≤ t-s → t-s ≤ τ.val →
        ∀ M u d : ℝ, 2 ≤ M → 1 ≤ u → 0 < d → d ≤ 1 →
          Except (ν : Measure Passage) (C*exp (-u))
            (First s t hst M d (C*√d*(M+u+log (1/d))^p)) := by
  obtain ⟨C,p,hC,hp,h⟩ := shape hl hs
  obtain ⟨H,hH,hf⟩ := choose_factor σ τ hC hp
  let L := max (2*C) (20*(H^p)^2)
  refine ⟨L,p*2,le_max_of_le_left (by linarith),by linarith,?_⟩
  intro s t hst ha hb M u d hM hu hd hd'
  let α : Time := ⟨t-s,sub_pos.mpr hst⟩
  obtain ⟨n,hw,h₁,h₂,hb'⟩ := hf α ha hb M u d hM hu hd hd'
  apply ((regular h (zero_le_one.trans hC) s α hu n).mono
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)).eventually
  filter_upwards [hl.geometry] with F hF hs' x x' y hx hx' hy hv
  have hi := hb'.fluctuation hF hs' hw h₁ h₂ hx hx' hy hv
  have he (x : ℝ) : observe F s α x y = fieldAt F s t hst x y := by
    simp [observe,α,fieldAt]
  rw [he,he] at hi
  apply hi.trans
  have hX : 0 ≤ M+u+log (1/d) := add_nonneg (by linarith)
    (log_nonneg ((one_le_div hd).mpr hd'))
  rw [mul_rpow (zero_le_one.trans hH) hX,mul_pow,
    show (M+u+log (1/d))^(p*2) = ((M+u+log (1/d))^p)^2 by
      rw [← rpow_mul_natCast hX];simp]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right (2*C) (20*(H^p)^2)) (sqrt_nonneg d)) (by positivity))
  exact le_of_eq (by ring)

end
end KPZ.Modulus
