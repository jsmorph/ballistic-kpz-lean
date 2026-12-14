module

public import KPZ.Hull.Upper

@[expose] public section

namespace KPZ.Hull

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Tests

variable {F : Filter ℕ} {C : ℕ → Setup} {P J R t r : ℕ} {c : Setup} {h K ε M : ℝ}

theorem strategy_feasible (a : Strategy c P t r) (hr : r+31009 ≤ R*t) (ω : Inputs) :
    ∃ u, Feasible c P t R ω (a.j ω) u ∧ u ≤ a.q ω+a.e ω := by
  obtain ⟨u,p,hp,hu,hv⟩ := a.path ω
  refine ⟨u,⟨?_,p,hp,fun _ hw => Setup.square_mono hr (hv _ hw)⟩,hu⟩
  apply (a.bound ω).trans
  exact_mod_cast (show r ≤ R*t by omega)

theorem strategy_mean (a : Strategy c P t r) (hr : r+31009 ≤ R*t) (h : ℝ) :
    h*a.meanJ - (a.meanQ+a.meanE) ≤ meanX c P t R h := by
  have ha : Allowed c P t R Set.univ := by
    intro ω
    obtain ⟨u,hu,_⟩ := strategy_feasible a hr ω
    exact ⟨_,Set.mem_univ _,u,hu⟩
  have hi : Integrable (fun ω => a.q ω+a.e ω) (inputs c.Λ) := a.iq.add a.ie
  have he (ω : Inputs) : h*a.j ω - (a.q ω+a.e ω) ≤ X c P t R h ω := by
    obtain ⟨u,hu,hq⟩ := strategy_feasible a hr ω
    exact (sub_le_sub le_rfl hq).trans (hu.le_X h)
  have hm := integral_mono ((a.ij.const_mul h).sub hi) (ha.integrable h) he
  simp only [Pi.sub_apply,integral_sub (a.ij.const_mul h) hi,integral_const_mul,
    integral_add a.iq a.ie] at hm
  exact hm

theorem repeated_mean (a : Strategy c P t r) (ht : 0 < t) {m : ℕ} (hm : 0 < m) (h : ℝ) :
    m*(h*a.meanJ-(a.meanQ+a.meanE)) ≤ meanX c P (t*m) (r+31009) h := by
  have hr : r*m+31009 ≤ (r+31009)*(t*m) := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ ht))
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hm) _
  have hu := strategy_mean (a.runs m) hr h
  rw [a.runs_meanJ,a.runs_meanQ,a.runs_meanE] at hu
  exact le_trans (le_of_eq (by ring)) hu

theorem Realizes.score {x : ℝ × ℝ} {a : Strategy c P t r}
    (ha : Realizes a x ε M) (h : ℝ) :
    (h*x.1-x.2-(|h|+2)*ε)*t ≤ h*a.meanJ-(a.meanQ+a.meanE) := by
  have hx := mul_le_mul_of_nonneg_left ha.velocity (abs_nonneg h)
  rw [← abs_mul] at hx
  linarith only [ha.error,ha.price,(abs_le.mp hx).1]

theorem lower_support {x : ℝ × ℝ} (hx : x ∈ attainable F C P)
    (hK : K < h*x.1-x.2) :
    ∃ R : ℕ, 2 ≤ R ∧ ∃ᶠ T : ℕ in atTop, ∀ᶠ n in F, K*T < meanX (C n) P T R h := by
  obtain ⟨ε,he,hu⟩ := exists_between (div_pos (sub_pos.mpr hK)
    (show 0 < |h|+2 by positivity))
  rw [lt_div_iff₀ (by positivity)] at hu
  obtain ⟨t,r,M,ht,_,ha⟩ := hx ε he
  refine ⟨r+31009,by omega,frequently_atTop.mpr fun N => ⟨t*(N+1),?_,?_⟩⟩
  · exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ ht)
  filter_upwards [ha] with n hn
  obtain ⟨a,ha⟩ := hn
  have hh : K < h*x.1-x.2-(|h|+2)*ε := by linarith only [hu]
  have hi := (mul_lt_mul_of_pos_right hh (Nat.cast_pos.mpr ht)).trans_le (ha.score h)
  have hr := (mul_lt_mul_of_pos_left hi (Nat.cast_pos.mpr (Nat.succ_pos N))).trans_le
    (repeated_mean a ht (Nat.succ_pos N) h)
  exact lt_of_eq_of_lt (by rw [Nat.cast_mul]; ring) hr

theorem MeanBound.supports [F.NeBot] (hb : MeanBound F C P h K) : Supports F C P h K := by
  intro x hx
  by_contra! hK
  obtain ⟨L,hL,hH⟩ := exists_between hK
  obtain ⟨R,hr,h⟩ := lower_support hx hH
  obtain ⟨T,hT,hT'⟩ := (h.and_eventually (hb R hr _ (sub_pos.mpr hL))).exists
  obtain ⟨n,hn,hn'⟩ := (hT.and hT').exists
  rw [add_sub_cancel] at hn'
  exact hn.not_ge hn'

theorem max_support {U : Ultrafilter ℕ} (hs : Spacing J P) :
    Supports (U:Filter ℕ) C P h K ↔ MeanBound (U:Filter ℕ) C P h K :=
  ⟨fun hK => hK.upper hs,MeanBound.supports⟩

end
end KPZ.Hull
