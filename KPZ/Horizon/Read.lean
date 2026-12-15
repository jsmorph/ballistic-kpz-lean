module

public import KPZ.Horizon.Output

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference
open Profiles hiding position
open KPZDirectedLandscape Intrinsic Drift Set

open Response (walk)

def readRow (n : ℕ) (x : Row) : Points := fun q => walk (site q n) x / (2*n)

def start (n : ℕ) := Prod.map (readRow n) (readRow n) ∘ increments ∘ Prod.fst (β := Environment)

def finish (τ : Time) (n : ℕ) :=
  Prod.map (readRow n) (readRow n) ∘ shifted (2*half τ.val n) (half τ.val n)

@[fun_prop] theorem measurable_readRow (n : ℕ) : Measurable (readRow n) :=
  Measurable.of_eval fun _ => (Response.measurable_walk _).div_const _

@[fun_prop] theorem measurable_start (n : ℕ) : Measurable (start n) := by
  unfold start
  fun_prop

@[fun_prop] theorem measurable_finish (τ : Time) (n : ℕ) : Measurable (finish τ n) := by
  have hm (m : ℕ) (k : ℤ) : Measurable (shifted m k) := by unfold shifted move; fun_prop
  exact ((measurable_readRow n).prodMap (measurable_readRow n)).comp (hm _ _)

theorem finish_law (τ : Time) (a b : Rate) (n : ℕ) :
    IdentDistrib (finish τ n) (start n) (doubleLaw a b) (doubleLaw a b) :=
  (shifted_law a b (2*half τ.val n) (half τ.val n)).comp
    ((measurable_readRow n).prodMap (measurable_readRow n))

theorem read_output (F : Row) (z : Environment) (h : ℝ) (n : ℕ) (q : ℚ) :
    readRow n (move (half h n) (gradient (ascend (2*half h n) F z))) q =
      scaledOutput h q n (gradient F,z) - scaledOutput h 0 n (gradient F,z) := by
  let m := 2*half h n
  have he (i : ℤ) : ascend m F z i = ascend m (Reference.profile (gradient F) 0) z i + F 0 := by
    simpa only [profile_gradient] using ascend_shift m (gradient F) (F 0) z i
  unfold readRow
  rw [moved_walk,he,he,add_sub_add_right_eq_sub,sub_div]
  simp [scaledOutput,Reference.height,site,m]

abbrev World := Seeds × Realization
abbrev Source := (Line × Line) × Passage

def lattice (a b : ℝ) (n : ℕ) (u : World) : Double :=
  (sampleRows a b n u.1,u.2.1 n)

def source (u : World) : Source := (lines u.1,u.2.2)
def first (u : World) : Draw := (u.1.1,u.2)

@[fun_prop] theorem measurable_lattice (a b : ℝ) (n : ℕ) : Measurable (lattice a b n) := by
  unfold lattice sampleRows input
  fun_prop

theorem finish_fst (a b : ℝ) (u : World) (τ : Time) (n : ℕ) (q : ℚ) :
    (finish τ n (lattice a b n u)).1 q =
      valueAt a τ.val q u.1.1.1 u.1.1.2 u.2.1 n - valueAt a τ.val 0 u.1.1.1 u.1.1.2 u.2.1 n := by
  have he := read_output (lower (sampleRows a b n u.1)) (u.2.1 n) τ.val n q
  simp only [lower,gradient_profile] at he
  exact he

theorem finish_snd (a b : ℝ) (u : World) (τ : Time) (n : ℕ) (q : ℚ) :
    (finish τ n (lattice a b n u)).2 q =
      scaledOutput τ.val q n (upperState a b u.1 u.2.1 n) -
      scaledOutput τ.val 0 n (upperState a b u.1 u.2.1 n) :=
  read_output (higher (sampleRows a b n u.1)) (u.2.1 n) τ.val n q

end
end KPZ.Horizon
