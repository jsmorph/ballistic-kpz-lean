module

public import KPZ.Trace.Later

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Filter Set Penalty Road Junction Hull Panels
open scoped NNReal Classical
noncomputable section

variable {f : Filter ℕ} {C : ℕ → Setup} {X : ℕ → Inputs → ℤ → ℤ}
  {W : ℕ → ℝ} {J P T d : ℕ} {M κ K : ℝ} {U : Ultrafilter ℕ}

theorem symmetrize {x : ℝ × ℝ} (hx : x ∈ attainable f C P) :
    (0,x.2) ∈ attainable f C P := by
  have h := Hull.convex f C P hx (Hull.reflect hx)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  convert h using 1
  ext <;> simp
  ring

theorem origin_of_support (h : ∀ a : ℝ, Supports f C P 0 a → 0 ≤ a) :
    (0,0) ∈ attainable f C P := by
  intro ε hε
  have he := mt (h (-ε/2)) (by linarith only [hε])
  unfold Supports at he
  push Not at he
  obtain ⟨x,hx,h₁⟩ := he
  apply ((symmetrize hx) _ (half_pos hε)).mono
  · simp
    linarith only [hε]
  change x.2+ε/2 ≤ 0+ε
  linarith only [h₁]

theorem Later.support (h : Later (U:Filter ℕ) C X W) (hs : Spacing J P)
    (hκ : 0 < κ) (hK : Supports (U:Filter ℕ) C P κ K)
    (hn : NoSlow (U:Filter ℕ) C P X (fun n => (C n).saving P (Panels.radius P)) W)
    (a : ℝ) (ha : Supports (U:Filter ℕ) C P 0 a) : 0 ≤ a := by
  by_contra! ha'
  let ε := -a/3
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨B,hB⟩ := h.usable
  have ht : 0 < Panels.radius P := by unfold Panels.radius margin; omega
  have hu := h.small_tail hs hκ hK ht hn (4*J)
  have hl := long_price hs hκ hK ha (fun n _ => X n) hB hu hε
    (by norm_num : (0:ℝ) < 1/3)
  obtain ⟨n,h₁,h₂⟩ := (hl.and (h.price ε hε (1/3) (by norm_num))).exists
  obtain ⟨N,⟨hp,hq⟩,hN⟩ := ((h₁.and h₂).and (eventually_gt_atTop 0)).exists
  have hh := (measureReal_union_le _ _).trans (add_le_add hp hq)
  have h₀ : (inputs (C n).Λ).real Set.univ ≤ (1:ℝ)/3+1/3 := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hh
    intro ω _
    simp only [mem_union,mem_ofPred_eq,zero_mul,zero_sub]
    have hN' : (0:ℝ) < N := by positivity
    unfold ε
    by_cases hy : -a/3*N < payment (C n) (X n ω) N ω
    · exact Or.inr hy
    exact Or.inl (by linarith only [hy,mul_neg_of_neg_of_pos ha' hN'])
  rw [probReal_univ] at h₀
  norm_num at h₀

theorem Later.origin (h : Later (U:Filter ℕ) C X W) (hs : Spacing J P)
    (hκ : 0 < κ) (hK : Supports (U:Filter ℕ) C P κ K)
    (hn : NoSlow (U:Filter ℕ) C P X (fun n => (C n).saving P (Panels.radius P)) W) :
    (0,0) ∈ attainable (U:Filter ℕ) C P :=
  origin_of_support (h.support hs hκ hK hn)

end
end KPZ.Trace
