module

public import KPZ.Realize.Uniform

@[expose] public section

namespace KPZ.Lower

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests Hull Realize

variable {F : Filter ℕ} {C : ℕ → Setup} {J P : ℕ} {h u a K ε : ℝ}

def values (F : Filter ℕ) (C : ℕ → Setup) (P : ℕ) (h : ℝ) :=
  (fun x : ℝ × ℝ => h*x.1-x.2) '' attainable F C P

def support (F : Filter ℕ) (C : ℕ → Setup) (P : ℕ) (h : ℝ) := sSup (values F C P h)

theorem roads (F : Filter ℕ) (C : ℕ → Setup) (hs : Spacing J P) :
    (0,roadBudget P) ∈ attainable F C P ∧ Interior F C P 0 := by
  have hj : (400000:ℝ) ≤ J := by exact_mod_cast hs.large
  have hv : 100002 ≤ (1-(1:ℝ)/2)*J := by linarith
  exact ⟨road F C hs hv (by norm_num),⟨(1/2,roadBudget P),road F C hs hv (by norm_num),
    by norm_num⟩⟩

theorem values_nonempty (F : Filter ℕ) (C : ℕ → Setup) (hs : Spacing J P) (h : ℝ) :
    (values F C P h).Nonempty := ⟨_,_,(roads F C hs).1,rfl⟩

theorem support_le (hs : Spacing J P) (hh : Supports F C P h K) : support F C P h ≤ K :=
  csSup_le (values_nonempty _ _ hs _) (by rintro _ ⟨x,hx,rfl⟩; exact hh x hx)

theorem supports_optimal (hh : Supports F C P h K) : Supports F C P h (support F C P h) :=
  fun x hx => le_csSup (s := values F C P h)
    ⟨K,by rintro _ ⟨y,hy,rfl⟩; exact hh y hy⟩ ⟨x,hx,rfl⟩

theorem approach (hs : Spacing J P) (x : ℝ × ℝ) (hx : x ∈ attainable F C P)
    (hk : K < h*x.1-x.2) :
    ∃ u a : ℝ, (u,a) ∈ attainable F C P ∧ Interior F C P u ∧ K < h*u-a := by
  obtain ⟨u,a⟩ := x
  obtain ⟨hz,hi⟩ := roads F C hs
  by_cases hu : u = 0
  · subst u
    exact ⟨0,a,hx,hi,hk⟩
  have hv : (|u|,a) ∈ attainable F C P := by
    rcases le_total 0 u with h|h
    · rwa [abs_of_nonneg h]
    rw [abs_of_nonpos h]
    exact Hull.reflect hx
  let g (b : ℝ) := h*(b*u)-(b*a+(1-b)*roadBudget P)
  have hc : Continuous g := by unfold g; fun_prop
  have hg : K < g 1 := by simpa [g] using hk
  have hb : ∀ᶠ b in 𝓝[<] (1:ℝ), 0 < b ∧ b < 1 ∧ K < g b := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds zero_lt_one),
      self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (hc.continuousAt.eventually (eventually_gt_nhds hg))] with b h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨b,h₁,h₂,h₃⟩ := hb.exists
  have he := Hull.convex F C P hx hz h₁.le (sub_nonneg.mpr h₂.le) (by ring)
  change (b*u+(1-b)*0,b*a+(1-b)*roadBudget P) ∈ _ at he
  rw [mul_zero,add_zero] at he
  refine ⟨_,_,he,⟨_,hv,?_⟩,h₃⟩
  rw [abs_mul,abs_of_pos h₁]
  exact mul_lt_of_lt_one_left (abs_pos.mpr hu) h₂

theorem near_support (F : Filter ℕ) (C : ℕ → Setup) (hs : Spacing J P) (h : ℝ) (he : 0 < ε) :
    ∃ u a : ℝ, (u,a) ∈ attainable F C P ∧ Interior F C P u ∧
      support F C P h-ε < h*u-a := by
  obtain ⟨_,⟨x,hx,rfl⟩,hk⟩ := exists_lt_of_lt_csSup (values_nonempty F C hs h)
    (sub_lt_self _ he)
  exact approach hs x hx hk

end
end KPZ.Lower
