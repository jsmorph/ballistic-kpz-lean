module

public import KPZ.Gain.Active
public import KPZ.MarkedRows.Selection

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

variable {n N M : ℕ} {K : Type} {s : ℝ≥0}

open Range Fields Calibration Barrier
open CurvatureVariance.Infra.Entropy

variable {L T : ℕ} {P : Partition s K} {u δ α : ℝ}
open MarkedRows
open scoped BigOperators
variable {C : ℝ} {i : Fin n} {k : K}

structure Selection (s : ℝ≥0) (n : ℕ) (C : ℝ) where
  x : Sample n → ℕ → ℤ
  R : Fin n → Sample n → ℝ
  mx : Measurable x
  mr : ∀ i, Measurable (R i)
  one : ∀ i ω, 1 ≤ R i ω
  ir : ∀ i, Integrable (R i) (grid s n)
  total : (∑ i, ∫ ω, R i ω ∂grid s n) ≤ C*n
  chosen : ∀ᵐ ω ∂grid s n, Chosen s ω (x ω) (fun i => R i ω)

theorem selections :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ≥0 in atTop, ∀ n : ℕ, 1 ≤ n → Nonempty (Selection s n C) := by
  obtain ⟨C,hC,h⟩ := selected
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with s hs n hn
  obtain ⟨x,R,a,b,c,d,e,f⟩ := hs n hn
  exact ⟨⟨x,R,a,b,c,d,e,f⟩⟩

namespace Selection

variable (q : Selection s n C)

def length (ω : Sample n) := ∑ i, q.R i ω

theorem length_integrable : Integrable q.length (grid s n) :=
  integrable_finsetSum _ fun i _ => q.ir i

theorem length_mean : (∫ ω, q.length ω ∂grid s n) ≤ C*n := by
  unfold length
  rw [integral_finsetSum _ fun i _ => q.ir i]
  exact q.total

theorem distance (hs : 0 < s) :
    ∀ᵐ ω ∂grid s n, ∀ i : Fin n, |(q.x ω i.val:ℝ)| ≤ q.length ω*spatialWidth s := by
  filter_upwards [q.chosen] with ω hw i
  let f := fun j : ℕ => (q.x ω j:ℝ)
  have hp := spatialWidth_pos hs
  have he (m : ℕ) (hm : m ≤ n) :
      |f m| ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m), q.R j ω) * spatialWidth s := by
    induction m with
    | zero => simp [f,hw.start]
    | succ m ih =>
      let j : Fin n := ⟨m,hm⟩
      have hh : Finset.univ.filter (fun k : Fin n => k.val < m+1) =
          insert j (Finset.univ.filter (fun k : Fin n => k.val < m)) := by
        ext k
        simp [Fin.ext_iff,j]
        omega
      rw [hh,Finset.sum_insert (by simp [j]),add_mul]
      exact (by simpa using abs_add_le (f (m+1) - f m) (f m) :
        |f (m+1)| ≤ |f (m+1)-f m| + |f m|).trans
        (add_le_add (hw.jump j) (ih (by omega)))
  exact (he i i.isLt.le).trans (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => zero_le_one.trans (q.one j ω))) hp.le)

end Selection

end
end KPZ.Gain
