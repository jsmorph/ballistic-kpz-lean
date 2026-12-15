module

public import KPZ.Barrier.Continuous.Compression
public import KPZ.Barrier.Continuous.Lift
public import KPZ.Barrier.Continuous.Read
public import KPZ.Barrier.Exponential

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Intervals HeightMoments Set Real
noncomputable section

variable {t τ : ℝ≥0} {n : ℕ} {S U : Set ℤ} {ξ : Timeline} {ω : Sample n}
  {D : Box} {x y : ℤ} {p : List ℕ} {r s R : ℝ}

variable {a c k p₀ : ℝ}

private theorem chance_le (ht : (t:ℝ) ≤ n) (hn : (n:ℝ) ≤ t+1) (hr : 1 ≤ r)
    (hs : 2*r ≤ speed*t) (hp : p₀ ≤ process.real {ξ | clipped t S U ξ ≤ r}) :
    (grid 1 n).real {ω | ¬Passage ω S U ((2+speed)*r)} ≤ 1-p₀ := by
  have hw : 2*r + speed ≤ (2+speed)*r := by
    linarith only [mul_le_mul_of_nonneg_left hr speed_pos.le]
  refine le_trans (b := (grid 1 n).real {ω | ¬Passage ω S U (2*r+speed)}) ?_
    ((chance ht hn (2*r) S U).trans ?_)
  · exact measureReal_mono (fun ω h h' => h (Passage.mono h' hw)) (measure_ne_top _ _)
  have he : {ξ | ¬PassageAt t S U ξ (2*r)} ⊆ {ξ | clipped t S U ξ ≤ r}ᶜ :=
    fun ξ h hh => h (of_clipped_lt (lt_of_le_of_lt hh (by linarith : r < 2*r)) hs)
  refine (measureReal_mono he (measure_ne_top _ _)).trans ?_
  rw [probReal_compl_eq_one_sub (measurableSet_le (measurable_clipped _ _ _) measurable_const)]
  exact sub_le_sub_left hp _

private theorem power (ht : 2 ≤ (t:ℝ)) (hn : (n:ℝ) ≤ t+1)
    (hr : (t:ℝ)^(45/100:ℝ) ≤ r) : (n:ℝ)^(45/100:ℝ) ≤ (2+speed)*r := by
  have hr' : 0 ≤ r := (rpow_nonneg t.coe_nonneg _).trans hr
  refine (rpow_le_rpow (Nat.cast_nonneg _) (show (n:ℝ) ≤ 2*t by linarith)
    (by norm_num : (0:ℝ) ≤ 45/100)).trans ?_
  rw [mul_rpow (by norm_num) t.coe_nonneg]
  exact mul_le_mul ((rpow_le_self_of_one_le (by norm_num) (by norm_num)).trans
    (le_add_of_nonneg_right speed_pos.le)) hr (by positivity) (by linarith [speed_pos])

private theorem rate {x B : ℝ} (ha : 0 < a) (hk : 1 ≤ k) (hn : k ≤ n)
    (h : x^2 ≤ exp B * (a*exp (-c*k) + exp (-(n:ℝ)/2))) :
    x ≤ √(exp B * (a+1)) * exp (-(min c (1/2)/2)*k) := by
  let d := min c (1/2)
  have hd : d ≤ c := min_le_left _ _
  have he : d ≤ 1/2 := min_le_right _ _
  have h₁ : exp (-c*k) ≤ exp (-d*k) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) (by linarith))
  have h₂ : exp (-(n:ℝ)/2) ≤ exp (-d*k) := by
    apply exp_le_exp.mpr
    linarith only [hn,mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ k)]
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ ha.le) h₂) (exp_pos _).le).trans_eq ?_)
  rw [mul_pow,sq_sqrt (by positivity),sq,← exp_add,
    show -(min c (1/2)/2)*k + -(min c (1/2)/2)*k = -d*k by unfold d;ring]
  ring

private theorem small_chance (he : (n:ℝ)*τ=t) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hr : 0 < r) (hs : 2*r ≤ speed*t) (S U : Set ℤ) :
    process.real {ξ | 2*r + 2*speed < clipped t S U ξ} ≤
      (grid τ n).real {ω | ¬Passage ω S U (2*r)} ∧
    (grid 1 n).real {ω | ¬Passage ω S U (2*r)} ≤
      (grid 1 n).real {ω | r < cost S U ω} := by
  refine ⟨real_bad he hτ hτ' _ _ _,measureReal_mono ?_ (measure_ne_top _ _)⟩
  intro ω hw
  have h₁ : (t:ℝ) ≤ n := he.symm.trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
    exact_mod_cast hτ'))
  refine lt_of_not_ge fun h => hw (passage_of_cost_lt (lt_of_le_of_lt h (by linarith)) ?_)
  exact hs.trans (mul_le_mul_of_nonneg_left h₁ speed_pos.le)

/-- Lemma 17.4 for every real time at least two. Only the starting set needs a size bound. -/
theorem signed_exponential (hp : 0 < p₀) (R : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ≥0, 2 ≤ t → ∀ r : ℝ, (t:ℝ)^(45/100:ℝ) ≤ r →
      ∀ (S : Box) (U : Set ℤ), S.Nonempty → S ⊆ band 0 (R*t) →
      p₀ ≤ process.real {ξ | clipped t S U ξ ≤ r} →
      ∀ k : ℝ, 1 ≤ k → process.real {ξ | C*k*r < clipped t S U ξ} ≤ C*exp (-c*k) := by
  let W := max R 0
  have hW : 0 ≤ W := le_max_right _ _
  let q := max 0 (1-p₀)
  have hq : q < 1 := max_lt zero_lt_one (by linarith)
  obtain ⟨a,c,ha,hc,hb⟩ := Barrier.signed_exponential (le_max_left 0 _) hq hW
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.and (compression hW))
  let M := √(exp (budget W)*(a+1))
  let C := speed*N + 2*a*(2+speed) + 2*speed + 2 + M
  have hM : 0 ≤ M := by unfold M; positivity
  have hv := speed_pos
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,min c (1/2)/2,hC,by positivity,?_⟩
  intro t ht r hr S U hS hS' hsuccess k hk
  have ht' : 2 ≤ (t:ℝ) := by exact_mod_cast ht
  have hr' : 1 ≤ r := (one_le_rpow (by linarith : 1 ≤ (t:ℝ)) (by norm_num : (0:ℝ) ≤ 45/100)).trans hr
  have hk' : 1 ≤ k*r := one_le_mul_of_one_le_of_one_le hk hr'
  rcases le_or_gt (speed*t) (C*k*r) with htriv|h
  · have h0 : {ξ | C*k*r < clipped t S U ξ} = ∅ :=
      eq_empty_of_forall_notMem fun ξ hξ => (not_le.mpr hξ) ((clipped_le _ _ _ _).trans htriv)
    rw [h0,measureReal_empty]
    positivity
  let n := ⌈(t:ℝ)⌉₊
  have htn : (t:ℝ) ≤ n := Nat.le_ceil _
  have hnt : (n:ℝ) ≤ t+1 := (Nat.ceil_lt_add_one t.coe_nonneg).le
  have h0 : C ≤ C*k*r := by rw [mul_assoc]; exact le_mul_of_one_le_right hC.le hk'
  have h₁ : speed*N < C := by unfold C; linarith [mul_pos ha (by linarith : 0 < 2+speed)]
  have hNn : N ≤ n := Nat.cast_le.mp (le_of_mul_le_mul_left
    ((h₁.le.trans (h0.trans h.le)).trans (mul_le_mul_of_nonneg_left htn hv.le)) hv)
  obtain ⟨hb,hg⟩ := hN n hNn
  have hupper : 2*a*(2+speed) + 2*speed + 2 ≤ C := by
    unfold C
    linarith only [hM,mul_nonneg hv.le (Nat.cast_nonneg (α := ℝ) N)]
  have h₂ : 2*speed+2 ≤ C := le_trans (by
    linarith only [mul_pos ha (by linarith : 0 < 2+speed)]) hupper
  have hsmall : 2*r ≤ speed*t := (mul_le_mul_of_nonneg_right
    ((show 2 ≤ C by linarith).trans (le_mul_of_one_le_right hC.le hk))
    (by linarith : 0 ≤ r)).trans h.le
  have hkn : k ≤ n := by
    apply le_of_mul_le_mul_left _ hv
    exact (mul_le_mul_of_nonneg_right (show speed ≤ C by linarith) (by linarith : 0 ≤ k)).trans
      ((le_mul_of_one_le_right (by positivity) hr').trans
        (h.le.trans (mul_le_mul_of_nonneg_left htn hv.le)))
  let u := (2+speed)*r
  have hu : 0 < u := by unfold u; positivity
  have hw : S ⊆ band 0 (W*n) := by
    intro x hx
    rw [mem_band]
    exact (mem_band.mp (hS' hx)).trans (mul_le_mul (le_max_left _ _) htn t.coe_nonneg hW)
  have hunit := hb u (power ht' hnt hr) S U hS hw
    ((chance_le htn hnt hr' hsmall hsuccess).trans (le_max_right _ _)) k hk
  let τ := t/n
  have hn : 0 < (n:ℝ) := by linarith
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : τ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast htn) (by positivity)
  have he : (n:ℝ)*τ=t := by
    rw [show τ=t/n from rfl,NNReal.coe_div,NNReal.coe_natCast,mul_div_cancel₀ _ hn.ne']
  have hv' : 2*(a*k*u) + 2*speed ≤ C*k*r := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_right hupper (zero_le_one.trans hk'),mul_le_mul_of_nonneg_left hk' hv.le,hk']
  obtain ⟨hl,hl'⟩ := small_chance he hτ hτ' (show 0 < a*k*u by positivity)
    (by linarith : 2*(a*k*u) ≤ speed*t) S U
  have hm : M ≤ C := by
    unfold C
    linarith only [mul_nonneg hv.le (Nat.cast_nonneg (α := ℝ) N),hv,
      mul_pos ha (by linarith : 0 < 2+speed)]
  refine le_trans (b := process.real {ξ | 2*(a*k*u)+2*speed < clipped t S U ξ})
    (measureReal_mono (fun ξ hξ => lt_of_le_of_lt hv' hξ) (measure_ne_top _ _))
    (hl.trans ((rate (B := budget W) ha hk hkn ?_).trans
      (mul_le_mul_of_nonneg_right hm (exp_pos _).le)))
  refine (hg τ hτ' (by rw [he];exact hnt) S hw U _).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (hl'.trans hunit) le_rfl) (exp_pos _).le

end

end KPZ.Barrier.RealTime
