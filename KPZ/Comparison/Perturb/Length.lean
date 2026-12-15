module

public import KPZ.Comparison.Perturb.Point

@[expose] public section

namespace KPZ.Comparison.Perturb

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape Motion

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}
  {κ : ℝ≥0} {m : ℕ}
  {a' d' : ℝ} {i' o' : ℤ}

structure Length (h : ℝ≥0) (V : ℝ) (m : ℕ) : Prop where
  scale : 1 ≤ h
  bound : 1 ≤ V
  low : 2*V*h ≤ m
  high : (m:ℝ) ≤ 4*V*h

theorem length_exists (hh : 1 ≤ h) (hv : 1 ≤ R) : ∃ m : ℕ, Length h R m := by
  have hx : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have h₀ := one_le_mul_of_one_le_of_one_le hv hx
  have h₁ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*R*h)
  exact ⟨⌈2*R*h⌉₊,hh,hv,Nat.le_ceil _,by linarith only [h₀,h₁]⟩

theorem compare_beta (hh : 0 < h) (ht : 0 < t) (hR : 1 ≤ R) (h₁ : (t:ℝ) ≤ R*h) :
    beta t ≤ R*beta h := by
  rcases le_total t h with hl|hl
  · exact (beta_mono ht hl).trans (le_mul_of_one_le_left (beta_pos _).le hR)
  have h₀ := (div_le_div_iff₀ (NNReal.coe_pos.mpr ht) (NNReal.coe_pos.mpr hh)).mp
    (beta_div_antitone hh hl)
  apply le_of_mul_le_mul_right _ (NNReal.coe_pos.mpr hh)
  linarith only [h₀,mul_le_mul_of_nonneg_left h₁ (beta_pos h).le]

structure Nearby (h t : ℝ≥0) (R : ℝ) (m : ℕ) : Prop where
  scale : h ≤ t
  long : R ≤ t
  width : spatialWidth m ≤ 2*spatialWidth t
  cost : beta t ≤ 5*R*beta h

theorem Length.far (hl : Length h R m) : 2*(h:ℝ) ≤ m := by
  have h₁ := le_mul_of_one_le_left h.coe_nonneg hl.bound
  linarith only [h₁,hl.low]

theorem Length.one (hl : Length h R m) : 1 ≤ (m:ℝ) := by
  linarith only [hl.far,show 1 ≤ (h:ℝ) by exact_mod_cast hl.scale]

theorem Length.away (hl : Length h R m) : (h:ℝ) < m := by
  linarith only [hl.far,hl.one]

theorem Length.near (hl : Length h R m) (h₁ : |(t:ℝ)-m| ≤ h) : Nearby h t R m := by
  have h₂ := abs_le.mp h₁
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast hl.scale
  have h₃ : (h:ℝ) ≤ t := by linarith only [h₂,hl.far]
  have ht := (zero_lt_one.trans_le hl.scale).trans_le (show h ≤ t from h₃)
  have hm : 0 < (m:ℝ≥0) := NNReal.coe_pos.mp
    (by simpa using zero_lt_one.trans_le hl.one)
  refine ⟨h₃,?_,width_double ht hm ?_,compare_beta (zero_lt_one.trans_le hl.scale) ht
    (by linarith only [hl.bound]) ?_⟩
  · linarith only [hl.low,hl.far,h₂,le_mul_of_one_le_right (zero_le_one.trans hl.bound) hh]
  · rw [NNReal.coe_natCast]
    linarith only [h₂,h₃]
  linarith only [h₂,hl.high,le_mul_of_one_le_left h.coe_nonneg hl.bound]

theorem Length.self (hl : Length h R m) : Nearby h m R m :=
  hl.near (by rw [NNReal.coe_natCast,sub_self,abs_zero]; exact h.coe_nonneg)

def IntegerClosed (S : Set ℝ) := ∀ x ∈ S, ∀ i : ℤ, x+i ∈ S

theorem integer_closure (hS : S.Countable) :
    ∃ V : Set ℝ, V.Countable ∧ S ⊆ V ∧ IntegerClosed V := by
  let V := Set.image2 (fun x : ℝ => fun i : ℤ => x+i) S Set.univ
  refine ⟨V,hS.image2 (Set.countable_univ) _,?_,?_⟩
  · exact fun x hx => ⟨x,hx,0,Set.mem_univ _,by simp⟩
  rintro x ⟨y,hy,i,_,rfl⟩ j
  exact ⟨y,hy,i+j,Set.mem_univ _,by simp [add_assoc]⟩

end
end KPZ.Comparison.Perturb
