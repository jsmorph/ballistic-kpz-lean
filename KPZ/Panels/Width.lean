module

public import KPZ.Panels.Lipschitz

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Junction Comparison Savings

def center (c : Setup) (X : ℤ → ℤ) (g : ℝ → ℝ) (a : ℕ) : Corner :=
  (atRow c X a - g a,a)

def width (M : ℝ) (m d : ℕ) := (2*M+1)*m+(M+2)*d

variable {k T m d a b : ℕ} {c : Setup} {X : ℤ → ℤ} {M E : ℝ}
  {S V : Finset Point} {p : Point}

theorem width_nonneg (hm : 0 ≤ M) (m d : ℕ) : 0 ≤ width M m d := by
  unfold width
  positivity

theorem excess_mono (h : S ⊆ V) : excess M S ≤ excess M V :=
  excess_le (excess_nonneg _ _) (fun _ hx _ hy => gap_le _ (h hx) (h hy))

theorem interval_range (hm : 0 ≤ M) (hab : a ≤ b) (he : excess M (segment c X a b) ≤ E)
    (hp : p ∈ segment c X a b) :
    |(p.1:ℝ)-a| ≤ (b:ℝ)-a ∧ |(p.2:ℝ)-atRow c X a| ≤ M*((b:ℝ)-a)+E := by
  have h₁ := segment_rows hp
  have h₂ : |(p.1:ℝ)-a| ≤ (b:ℝ)-a := by
    exact_mod_cast (show |p.1-(a:ℤ)| ≤ (b:ℤ)-a by rw [abs_le]; omega)
  have h₃ := (gap_le M (sample_mem le_rfl hab) hp).trans he
  simp only [speedGap,sample,Int.cast_natCast] at h₃
  exact ⟨h₂,by linarith only [h₃,mul_le_mul_of_nonneg_left h₂ hm]⟩

theorem interval_near (hm : 0 ≤ M) (hab : a ≤ b) (ht : b ≤ a+m)
    (he : excess M (segment c X a b) ≤ E) (hp : p ∈ thick d (segment c X a b)) :
    |(p.1:ℝ)-a| ≤ m+d ∧ |(p.2:ℝ)-atRow c X a| ≤ M*m+E+d := by
  obtain ⟨x,hx,hd⟩ := mem_thick.mp hp
  obtain ⟨h₁,h₂⟩ := interval_range hm hab he hx
  have h₃ : |(p.1:ℝ)-x.1| ≤ d := by exact_mod_cast (distance_bounds.mp hd).1
  have h₄ : |(p.2:ℝ)-x.2| ≤ d := by exact_mod_cast (distance_bounds.mp hd).2
  have ht' : (b:ℝ) ≤ a+m := by exact_mod_cast ht
  constructor
  · exact (abs_sub_le _ (x.1:ℝ) _).trans (by linarith only [h₁,h₃,ht'])
  exact (abs_sub_le _ (x.2:ℝ) _).trans (by
    linarith only [h₂,h₄,mul_le_mul_of_nonneg_left ht' hm])

theorem shear_near (hm : 0 ≤ M) (hab : a ≤ b) (ht : b ≤ a+m)
    (he : excess M (segment c X a b) ≤ E) (hp : p ∈ thick d (segment c X a b))
    (T : ℕ) (σ : Signs k) :
    let f := coords true (shearing T M σ)
    let z := center c X (shearing T M σ) a
    |(f p).2-z.2| ≤ width M m d ∧ |(f p).1-z.1|+|(f p).2-z.2| ≤ width M m d+E := by
  obtain ⟨h₁,h₂⟩ := interval_near hm hab ht he hp
  have h₃ := (shear_abs T σ hm a p.1).trans (mul_le_mul_of_nonneg_left h₁ hm)
  change |(p.1:ℝ)-a| ≤ _ ∧
    |((p.2:ℝ)-shearing T M σ p.1)-((atRow c X a:ℝ)-shearing T M σ a)|+|(p.1:ℝ)-a| ≤ _
  unfold width
  constructor
  · linarith only [h₁,mul_nonneg hm (Nat.cast_nonneg m),mul_nonneg hm (Nat.cast_nonneg d),
    Nat.cast_nonneg (α := ℝ) d]
  rw [sub_sub_sub_comm]
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  linarith only [h₁,h₂,h₃]

theorem one_block (hm : 0 ≤ M) (hab : a ≤ b) (he : excess M (segment c X a b) ≤ E)
    {i : ℕ} (σ : Signs k) (hi : i < k) (ha : i*T ≤ a) (hb : b ≤ (i+1)*T) :
    |(center c X (shearing T M σ) b).1-(center c X (shearing T M σ) a).1| ≤
      M*((b:ℝ)-a)-(signedMove c X T σ b-signedMove c X T σ a)+2*E := by
  have hx := (interval_range hm hab he (sample_mem hab le_rfl)).2
  simp only [sample] at hx
  have he' := (excess_nonneg _ _).trans he
  rw [center,center]
  dsimp only
  rw [sub_sub_sub_comm,shearing_on σ hi ha hab hb,signedMove_on c X σ hi ha hab hb]
  rw [abs_le] at hx ⊢
  rcases sign_cases σ i with h|h <;> rw [h] <;> constructor <;> linarith only [hx.1,hx.2,he']

end
end KPZ.Panels
