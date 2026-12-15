module

public import KPZ.Response.CutValidity
public import KPZ.Response.EarlyWindow
public import KPZ.Response.CutMass

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks

namespace Experiment

open Truncation Motion

def combined (e : Experiment) (z : ℤ) (p : Slices) := e.X z p + e.Y z p

def active (e : Experiment) : Set Slices := {p | ∃ z, 0 < e.combined z p}

variable {e : Experiment} {n t N : ℝ≥0} {L D B C R g : ℝ} {p : Slices} {z : ℤ}

theorem combined_measurable (e : Experiment) (z : ℤ) : Measurable (e.combined z) :=
  (e.X_measurable z).add (e.Y_measurable z)

theorem combined_nonneg (e : Experiment) (z : ℤ) (p : Slices) : 0 ≤ e.combined z p :=
  add_nonneg (e.X_nonneg z p) (e.Y_nonneg z p)

theorem active_measurable (e : Experiment) : MeasurableSet e.active := by
  rw [active,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun z => measurableSet_lt measurable_const (e.combined_measurable z)

private theorem long_start_zero (h : p.1 ∉ longStart n 0) (z : ℤ) : p.1 ∉ longStart n z := by
  intro hh
  obtain ⟨i,hi,B,w,hw,hl⟩ := Set.mem_iUnion₂.mp hh
  refine h (Set.mem_iUnion₂.mpr ⟨i,hi,B,w,hw,lt_of_le_of_lt ?_ hl⟩)
  simp only [distanceLimit,Int.natAbs_zero,Nat.cast_zero,max_eq_left (by positivity :
    0 ≤ (n:ℝ)^4)]
  exact div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)

theorem has_near (hn : 8 ≤ (n:ℝ)) (he : e.Admissible ⌊(n:ℝ)^2⌋₊ g)
    (hp : Marked p) (hD : 0 ≤ D) (hL : 4+3*D ≤ L)
    (h : p ∉ exception n 0 D) (hz : 0 < e.combined z p) :
    z ∈ sites n ∧ e.Near z p L := by
  have h₀ := long_start_zero (p := p) (n := n) (fun h' => h (.inl h')) z
  have hs : p.2 ∉ badSlope n D := fun h' => h (.inr ⟨mem_sites.mpr (by simp),h'⟩)
  have hi : z ∈ sites n := by
    by_contra hi
    obtain ⟨hx,hy⟩ := absent hn he.supported hi h₀
    simp [combined,hx,hy] at hz
  obtain ⟨hg,hh⟩ := good_gradient hn he.supported hi hD h₀ hs
  obtain ⟨ht,hl,hr⟩ := near hg hp hz
  exact ⟨hi,ht,hl.trans (by linarith),hr.trans (by linarith)⟩

theorem exception_at_cut (hn : 8 ≤ (n:ℝ)) (ht : t ≤ N) (hN : (N:ℝ) ≤ (n:ℝ)^2)
    (hC : 1 ≤ C) (h : ∀ s : ℝ≥0, (s:ℝ) ≤ (n:ℝ)^2 →
      (clocks s).real (badSlope n D) ≤ C*(n:ℝ)^10*exp (-scale n)) :
    (cutsLaw N t).real (exception n 0 D) ≤ 4*(3+C)*(n:ℝ)^10*exp (-scale n) := by
  have ht' := NNReal.coe_le_coe.mpr ht
  have h' : (((N:ℝ)-t).toNNReal:ℝ) ≤ (n:ℝ)^2 := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht')]
    exact (sub_le_self _ t.coe_nonneg).trans hN
  have h₀ : (0:ℤ) ∈ sites n := mem_sites.mpr (by simp)
  rw [cutsLaw,Real.toNNReal_coe]
  refine (exception_bound hn (ht'.trans hN) hC (h _ h') 0).trans_eq ?_
  have hC₀ := zero_lt_one.trans_le hC
  rw [mul_pow,errorScale,mul_pow,mul_pow,sq_sqrt (by positivity),← pow_mul,sq (exp _),← exp_add,
    show -scale n/2 + -scale n/2 = -scale n by ring]
  simp only [envelope,h₀,ite_true,Int.natAbs_zero,Nat.cast_zero,neg_zero,zero_div,exp_zero]
  ring

theorem active_bound (hn : 8 ≤ (n:ℝ)) (ht : t ≤ N) (hN : (N:ℝ) ≤ (n:ℝ)^2)
    (he : e.Admissible ⌊(n:ℝ)^2⌋₊ g) (hg : 2*R+1 < g)
    (hD : 0 ≤ D) (hL : 4+3*D ≤ L) (hC : 1 ≤ C)
    (h : ∀ s : ℝ≥0, (s:ℝ) ≤ (n:ℝ)^2 →
      (clocks s).real (badSlope n D) ≤ C*(n:ℝ)^10*exp (-scale n))
    (hB : 1 ≤ B) (hm : ∀ x : ℤ, (cutsLaw N t).real {p | ¬Displacement x L R p} ≤
        B*N*exp (-scale n)) :
    (cutsLaw N t).real e.active ≤ (4*(3+C)+3*B)*(n:ℝ)^10*exp (-scale n) := by
  let F := fun x => {p | ¬Displacement x L R p}
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hc : ((sources n).card:ℝ) ≤ 3*(n:ℝ)^2 := by
    rw [sources,window_card]
    push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^2),one_le_pow₀ hn₁ (n := 2)]
  have hf : (cutsLaw N t).real (⋃ x ∈ sources n, F x) ≤ 3*B*(n:ℝ)^10*exp (-scale n) := by
    refine (measureReal_biUnion_finset_le _ F).trans
      ((Finset.sum_le_sum (fun i _ => hm i)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    calc
      _ ≤ 3*(n:ℝ)^2 * (B*(n:ℝ)^2*exp (-scale n)) := by gcongr
      _ = 3*B*(n:ℝ)^4*exp (-scale n) := by ring
      _ ≤ _ := by gcongr; norm_num
  have herr := exception_at_cut hn ht hN hC h
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add herr hf).trans_eq (by ring)))
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [marked_at N t] with p hp h'
  obtain ⟨z,hz⟩ := h'
  by_cases hx : p ∈ exception n 0 D
  · exact Or.inl hx
  refine Or.inr (by_contra fun h' => ?_)
  exact separated he hg (fun i hi => by_contra fun h'' => h' (Set.mem_iUnion₂.mpr ⟨i,hi,h''⟩))
    (has_near hn he hp hD hL hx hz).2

open Fields Calibration

theorem early_active {ε : ℝ} (ha : AngularContraction) (hc : Fields.CenteredTail)
    (hg : BetaGrowth) (hs : SuperlinearLoss) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ n : ℝ≥0 in atTop,
      ∀ N : ℝ≥0, n ≤ N → (N:ℝ) ≤ (n:ℝ)^2 → ∀ t : ℝ≥0, 0 < t →
      (t:ℝ) ≤ (n:ℝ)^(1-ε) → ∀ e : Experiment,
      e.Admissible ⌊(n:ℝ)^2⌋₊ ((n:ℝ)^(-a)*spatialWidth n) →
        (cutsLaw N t).real e.active ≤ C*(n:ℝ)^10*exp (-scale n) := by
  obtain ⟨b,C,_,hC,h⟩ := slope_control ha hc hg hs
  obtain ⟨a,B,ha,hB,hm⟩ := early_displacement ha hc hg hs hε hε'
  have ht := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hC₀ := zero_lt_one.trans_le hC
  have hB₀ := zero_lt_one.trans_le hB
  refine ⟨a,4*(3+C)+3*B,ha,by positivity,?_⟩
  filter_upwards [ht.eventually_ge_atTop 8,h,hm b] with n hn h hm N hnN hN t ht ht' e he
  obtain ⟨D,hD,hL,h⟩ := h
  obtain ⟨R,_,hg,hm⟩ := hm N hnN t ht ht'
  change 8 ≤ (n:ℝ) at hn
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  have htn : t ≤ n := NNReal.coe_le_coe.mp (ht'.trans
    (by simpa using rpow_le_rpow_of_exponent_le hn₁ (show 1-ε ≤ 1 by linarith)))
  exact active_bound hn (htn.trans hnN) hN he hg hD (hL _ le_rfl) hC h hB hm

end Experiment

end Response

end
end KPZ
