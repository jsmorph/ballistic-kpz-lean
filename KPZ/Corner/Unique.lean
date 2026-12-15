module

public import KPZ.Corner.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem Solves.unique {u : ℕ → ℤ} {N : ℕ} {p q : Shape → ℝ → ℝ}
    (hp : Solves u N p) (hq : Solves u N q) (D : Shape) (hD : Fits u N D)
    (t : ℝ) (ht : 0 ≤ t) : p D t = q D t := by
  induction D using Finset.strongInductionOn generalizing t with
  | _ D ih =>
    obtain ⟨hp₀,hpc,hpd⟩ := hp D hD
    obtain ⟨hq₀,hqc,hqd⟩ := hq D hD
    have hz : p D 0 = q D 0 := hp₀.trans hq₀.symm
    rcases ht.eq_or_lt with rfl | ht
    · exact hz
    let a := ((corners D).card : ℝ)
    let f s := (p D s - q D s) * Real.exp (a*s)
    have hc : ContinuousOn f (Set.Icc 0 t) :=
      ((hpc.sub hqc).mono Set.Icc_subset_Ici_self).mul (by fun_prop)
    have hd (s : ℝ) (hs : s ∈ Set.Ioo 0 t) : HasDerivAt f 0 s := by
      have hr : rate p D s - rate q D s = -a*(p D s - q D s) := by
        unfold rate
        rw [← Finset.sum_sub_distrib]
        calc
          _ = ∑ _ ∈ corners D, -(p D s - q D s) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [ih _ (Finset.erase_ssubset (mem_corners.mp hx).1) (hD.erase hx) s hs.1.le]
            ring
          _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; unfold a; ring
      have h := ((hpd s hs.1).sub (hqd s hs.1)).mul
        (((hasDerivAt_id' s).const_mul a).exp)
      rw [hr,Pi.sub_apply] at h
      convert h using 1
      ring
    obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) ht hc hd
    have he := (div_eq_zero_iff.mp hs.symm).resolve_right (sub_ne_zero.mpr ht.ne')
    simp only [f,hz,sub_self,zero_mul,sub_zero,mul_eq_zero,Real.exp_ne_zero,or_false,
      sub_eq_zero] at he
    exact he

end
end KPZ.Corner
