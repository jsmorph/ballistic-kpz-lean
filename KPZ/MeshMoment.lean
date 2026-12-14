module

public import KPZ.MeshCut
public import KPZ.MeshSpeed
public import KPZ.TiltSeries

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Real Filter Topology
open scoped NNReal
noncomputable section

variable {n i : ℕ}

def tiltExp (Λ : ℕ) (p z : ℝ) (x : ℤ) (u : Block n) := exp (z * tilt Λ u x p)

def partition (Λ : ℕ) (p z : ℝ) (n : ℕ) := ∫ u, tiltExp Λ p z 0 u ∂law Λ n

@[fun_prop] theorem measurable_tiltExp (Λ : ℕ) (p z : ℝ) (x : ℤ) :
    Measurable (tiltExp (n := n) Λ p z x) :=
  (measurable_const.mul (measurable_tilt Λ n x p)).exp

theorem tiltExp_integrable (Λ : ℕ) (p z : ℝ) (x : ℤ) (n : ℕ) :
    Integrable (tiltExp Λ p z x) (law Λ n) := by
  apply integral_exp_bound (measurable_tilt Λ n x p) (B := (1+|p|)*n)
  intro u
  rw [abs_of_nonneg (tilt_bounds Λ u x p).1]
  exact (tilt_bounds Λ u x p).2

theorem integral_tiltExp (Λ : ℕ) (p z : ℝ) (x : ℤ) (n : ℕ) :
    ∫ u, tiltExp Λ p z x u ∂law Λ n = partition Λ p z n := by
  simpa only [tiltExp,partition,tilt_translate,zero_add] using
    integral_preserving (reindex_law Λ n (Equiv.addRight x)) (measurable_tiltExp Λ p z 0)

def initial (i : ℕ) (ω : Fin n → Slice) : Slice := collapse (part 0 i ω)

theorem initial_law (Λ : ℕ) (hi : i ≤ n) :
    MeasurePreserving (initial i) (grid (tau Λ) n) (clocks (i*tau Λ)) :=
  (collapse_grid _ _).comp (part_grid _ (show 0+i ≤ n by omega))

theorem cut_law (Λ : ℕ) (hi : i < n) :
    MeasurePreserving (fun ω => (initial i ω,suffix i ω))
      (grid (tau Λ) n) ((clocks (i*tau Λ)).prod (law Λ (n-(i+1)))) := by
  have hs {k : ℕ} (h : i+1+k = n) :
      MeasurePreserving (fun ω => (initial i ω,layers (part (i+1) k ω)))
        (grid (tau Λ) n) ((clocks (i*tau Λ)).prod (law Λ k)) := by
    subst n
    have h₁ := initial_law Λ (show i ≤ i+1 by omega)
    have h₂ := (h₁.prod (bits_law Λ k)).comp (split_grid (tau Λ) (i+1) k)
    have e (ω : Fin (i+1+k) → Slice) : initial i (part 0 (i+1) ω) = initial i ω := by
      have ha : part 0 i (part 0 (i+1) ω) = part 0 i ω := by
        funext j
        rw [part_apply (by omega),part_apply (by omega),part_apply (by omega)]
        simp
      rw [initial,ha]
      rfl
    simpa only [Function.comp_def, Prod.map_apply,e] using! h₂
  exact hs (k := n-(i+1)) (by omega)

def jumpTerm (Λ : ℕ) (p z : ℝ) (i : ℕ) (a : ℤ × ℕ) (x : ℤ) (ω : Fin n → Slice) :=
  pointWeight p z a (initial i ω) * tiltExp Λ p z x (suffix i ω)

theorem jumpTerm_law (Λ : ℕ) (p z : ℝ) (a : ℤ × ℕ) (x : ℤ) (hi : i < n) :
    Integrable (jumpTerm Λ p z i a x) (grid (tau Λ) n) ∧
    (∫ ω, jumpTerm Λ p z i a x ω ∂grid (tau Λ) n) =
      (∫ η, pointWeight p z a η ∂clocks (i*tau Λ)) * partition Λ p z (n-(i+1)) := by
  have h := cut_law Λ hi
  have hf : Measurable (pointWeight p z a) :=
    measurable_const.indicator (point a.1 a.2).measurable_arrived
  have hfi : Integrable (pointWeight p z a) (clocks (i*tau Λ)) :=
    (integrable_const _).indicator (point a.1 a.2).measurable_arrived
  refine ⟨h.integrable_comp_of_integrable (hfi.mul_prod (tiltExp_integrable Λ p z x _)),?_⟩
  have hm : Measurable (fun v : Slice × Block (n-(i+1)) =>
      pointWeight p z a v.1 * tiltExp Λ p z x v.2) := hf.comp measurable_fst |>.mul
        ((measurable_tiltExp Λ p z x).comp measurable_snd)
  exact (integral_preserving h hm).trans (by rw [integral_prod_mul,integral_tiltExp])


def jumpWeight (Λ : ℕ) (p z : ℝ) (i : ℕ) (a : ℤ × ℕ) (ω : Fin n → Slice) :=
  exp (z * (|p| - Λ)) *
    (jumpTerm Λ p z i a (a.1-1) ω + jumpTerm Λ p z i a (a.1+1) ω)

def recordWeight (Λ : ℕ) (p z : ℝ) (a : ℤ × ℕ) (ω : Fin n → Slice) :=
  pointWeight p z a (collapse ω) + ∑ i ∈ Finset.range n, jumpWeight Λ p z i a ω

theorem pointWeight_nonneg (p z : ℝ) (a : ℤ × ℕ) (ω : Slice) :
    0 ≤ pointWeight p z a ω := Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _

theorem jumpWeight_nonneg (Λ : ℕ) (p z : ℝ) (i : ℕ) (a : ℤ × ℕ) (ω : Fin n → Slice) :
    0 ≤ jumpWeight Λ p z i a ω := by
  have h := pointWeight_nonneg p z a (initial i ω)
  unfold jumpWeight jumpTerm tiltExp
  positivity

theorem recordWeight_nonneg (Λ : ℕ) (p z : ℝ) (a : ℤ × ℕ) (ω : Fin n → Slice) :
    0 ≤ recordWeight Λ p z a ω := add_nonneg (pointWeight_nonneg _ _ _ _)
      (Finset.sum_nonneg fun _ _ => jumpWeight_nonneg _ _ _ _ _ _)

theorem record_upper (Λ : ℕ) (p : ℝ) {z : ℝ} (hz : 0 ≤ z)
    {ω : Fin n → Slice} (hω : ∀ i, Consistent (ω i)) :
    ∃ a, tiltExp Λ p z 0 (layers ω) ≤ recordWeight Λ p z a ω := by
  obtain ⟨i,hi,x,k,hk,h⟩ := cut_tilt Λ p hω
  refine ⟨(x,k), (exp_monotone (mul_le_mul_of_nonneg_left h hz)).trans ?_⟩
  have he : pointWeight p z (x,k) (initial i ω) = exp (z * (k + p*x)) :=
    Set.indicator_of_mem hk _
  unfold recordWeight
  rcases hi.eq_or_lt with rfl|hi
  · rw [continuation,ite_eq_right (lt_irrefl _),add_zero,← he,initial,part_self]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => jumpWeight_nonneg _ _ _ _ _ _)
  apply le_add_of_nonneg_of_le (pointWeight_nonneg _ _ _ _)
  apply le_trans _ (Finset.single_le_sum (f := fun j => jumpWeight Λ p z j (x,k) ω)
    (fun _ _ => jumpWeight_nonneg _ _ _ _ _ _) (Finset.mem_range.mpr hi))
  simp only [continuation,ite_eq_left hi,jumpWeight,jumpTerm,he,tiltExp]
  rw [mul_add,exp_add,mul_add z (|p| - Λ),exp_add (z*(|p| - Λ))]
  rcases max_choice (tilt Λ (suffix i ω) (x-1) p) (tilt Λ (suffix i ω) (x+1) p) with e | e
  · rw [e,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply le_add_of_nonneg_right
    positivity
  · rw [e,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply le_add_of_nonneg_left
    positivity

end
end KPZ.Penalty
