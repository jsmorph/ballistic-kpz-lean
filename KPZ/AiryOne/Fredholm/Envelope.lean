module

public import KPZ.AiryOne.Fredholm.Dominated

@[expose] public section

namespace KPZ.AiryOne

open MeasureTheory Filter Set Topology KPZDirectedLandscape
open scoped NNReal ENNReal
noncomputable section

variable {m k : ℕ} {x y u v A B c M : ℝ} {ξ b : Fin m → ℝ}

open Fredholm Real

abbrev HeightKernel := ℝ → ℝ → ℝ → ℝ → ℝ

def Fast (H : ℕ → HeightKernel) : Prop :=
  ∀ x y A : ℝ, ∀ᶠ M : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ u v : ℝ, A ≤ u → A ≤ v → |H n x y u v| ≤ C * exp (-M*(u+v))

def assemble (H : HeightKernel) (ξ : Fin m → ℝ) (hξ : StrictMono ξ)
    (w z : Tag m) :=
  H (ξ w.1) (ξ z.1) w.2 z.2 - orderedHeat ξ hξ w.1 z.1 w.2 z.2

variable {H : ℕ → HeightKernel} {i j : Fin m} {d : ℝ}

theorem heat_complete (hij : i < j) (hd : 0 < d) (hv : B ≤ v) (u : ℝ) :
    amount (i,u) (j,v) + -((u-v)^2)/(4*d) ≤
      d*(i.val+1/2)^2 - (j.val-i.val-(1:ℝ))*B := by
  have h₁ : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  have h₂ := mul_le_mul_of_nonneg_left hv (show 0 ≤ (j.val:ℝ)-i.val-1 by linarith)
  have h₃ : ((i.val:ℝ)+1/2)*(u-v) + -((u-v)^2)/(4*d) ≤ d*(i.val+1/2)^2 := by
    field_simp
    nlinarith only [sq_nonneg (u-v-2*d*(i.val+1/2))]
  simp only [amount]
  linarith only [h₂,h₃]

theorem heat_domination (ξ : Fin m → ℝ) (hξ : StrictMono ξ) (i j : Fin m) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℝ, B ≤ v →
      exp (amount (i,u) (j,v)) * |orderedHeat ξ hξ i j u v| ≤ C := by
  by_cases hij : i < j
  · have hd := sub_pos.mpr (hξ hij)
    refine ⟨exp ((ξ j-ξ i)*(i.val+1/2)^2 - (j.val-i.val-(1:ℝ))*B) /
      Real.sqrt (4*Real.pi*(ξ j-ξ i)),by positivity,fun u v hv => ?_⟩
    rw [orderedHeat,dite_eq_left hij,heatKernel,abs_of_nonneg (by dsimp;positivity),
      ← mul_div_assoc,← exp_add]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (heat_complete hij hd hv u)) (sqrt_nonneg _)
  exact ⟨0,le_rfl,fun u v _ => by simp [orderedHeat,hij]⟩

theorem common_domination (h : Fast H) (i j : Fin m) (x y A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ u v : ℝ, A ≤ u → A ≤ v →
      exp (amount (i,u) (j,v)) * |H n x y u v| ≤ C := by
  obtain ⟨M,⟨C,hC,hh⟩,hM⟩ := ((h x y A).and (eventually_ge_atTop ((i.val:ℝ)+1))).exists
  let R := ((i.val:ℝ)+1/2-M)*A + (1/2-j.val-M)*A
  refine ⟨C*exp R,by positivity,?_⟩
  filter_upwards [hh] with n hn u v hu hv
  apply (mul_le_mul_of_nonneg_left (hn _ _ hu hv) (exp_pos (amount (i,u) (j,v))).le).trans
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [exp_le_exp]
  have h₁ := mul_le_mul_of_nonpos_left hu (show (i.val:ℝ)+1/2-M ≤ 0 by linarith)
  have h₂ := mul_le_mul_of_nonpos_left hv (show (1/2:ℝ)-j.val-M ≤ 0 by linarith)
  simp only [amount,R]
  linarith only [h₁,h₂]

theorem pair_domination (h : Fast H) (ξ b : Fin m → ℝ) (hξ : StrictMono ξ) (i j : Fin m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ u v : ℝ, b i < u → b j < v →
      exp (amount (i,u) (j,v)) * |assemble (H n) ξ hξ (i,u) (j,v)| ≤ C := by
  obtain ⟨C,hC,hc⟩ := common_domination h i j (ξ i) (ξ j) (min (b i) (b j))
  obtain ⟨D,hD,hd⟩ := heat_domination ξ hξ i j (b j)
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hc] with n hn u v hu hv
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (exp_nonneg _))
  rw [mul_add]
  exact add_le_add (hn u v ((min_le_left _ _).trans hu.le) ((min_le_right _ _).trans hv.le))
    (hd u v hv.le)

theorem envelope (h : Fast H) (ξ b : Fin m → ℝ) (hξ : StrictMono ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Envelope b C (assemble (H n) ξ hξ) := by
  choose C hC hh using pair_domination h ξ b hξ
  obtain ⟨D,hd⟩ := (Set.finite_range (fun w : Fin m × Fin m => C w.1 w.2)).bddAbove
  have he := eventually_all.mpr fun i => eventually_all.mpr (hh i)
  refine ⟨max D 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  filter_upwards [he] with n hn x hx y hy
  exact (hn x.1 y.1 x.2 y.2 hx hy).trans
    (le_max_of_le_left (hd (mem_range_self (x.1,y.1))))

end
end KPZ.AiryOne
