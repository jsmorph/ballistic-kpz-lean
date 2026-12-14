module

public import KPZ.Response.MarkTime
public import KPZ.Reversal.Scores
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Marks

open scoped ENNReal

def potential (ω : Slice) : ℝ≥0∞ :=
  ∑' x : ℤ, ENNReal.ofReal (exp (-(x.natAbs : ℝ))) * depthExp x 1 ω

@[fun_prop] theorem measurable_potential : Measurable potential :=
  Measurable.tsum fun x => measurable_const.mul (depthExp_measurable x 1)

theorem potential_finite (t : ℝ≥0) : ∫⁻ ω, potential ω ∂clocks t < ∞ := by
  unfold potential
  rw [lintegral_tsum (f := fun x : ℤ => fun ω => ENNReal.ofReal (exp (-(x.natAbs : ℝ))) *
    depthExp x 1 ω) (fun x => (measurable_const.mul (depthExp_measurable x 1)).aemeasurable)]
  have hs : Summable (fun x : ℤ => exp (-(x.natAbs : ℝ))) := by
    simpa [summable_int_iff_summable_nat_and_neg] using
      (And.intro summable_exp_neg_nat summable_exp_neg_nat)
  refine lt_of_le_of_lt (b := ∑' x : ℤ, ENNReal.ofReal (exp (-(x.natAbs : ℝ))) *
    ENNReal.ofReal (exp (branching 1*t))) (tsum_le_tsum fun x => ?_) ?_
  · rw [lintegral_const_mul _ (depthExp_measurable _ _)]
    exact mul_le_mul_right (depthExp_bound _ _ zero_le_one) _
  · rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) hs]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

def level (ω : Slice) := ⌈log (1 + (potential ω).toReal)⌉₊

@[fun_prop] theorem measurable_level : Measurable level := by
  exact Nat.measurable_ceil.comp (show Measurable (fun ω => log (1 + (potential ω).toReal)) by fun_prop)

structure Tame (L : ℕ) (ω : Slice) : Prop where
  consistent : Consistent ω
  bound : ∀ x : ℤ, ∀ B, depth (ω B) x ≤ x.natAbs + L

theorem tame (t : ℝ≥0) : ∀ᵐ ω ∂clocks t, Tame (level ω) ω := by
  filter_upwards [clocks_consistent t, ae_lt_top measurable_potential
    (potential_finite t).ne] with ω hc hω
  refine ⟨hc,fun x B => ?_⟩
  have he : ENNReal.ofReal (exp ((depth (ω B) x : ℝ) - x.natAbs)) ≤ potential ω := by
    rw [sub_eq_neg_add,exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    refine le_trans ?_ (le_tsum (fun i : ℤ =>
      ENNReal.ofReal (exp (-(i.natAbs : ℝ))) * depthExp i 1 ω) x)
    gcongr
    unfold depthExp
    exact le_iSup_of_le B (by simp)
  have hr := ENNReal.toReal_mono hω.ne he
  rw [ENNReal.toReal_ofReal (exp_pos _).le] at hr
  have hm := (le_log_iff_exp_le (by positivity : 0 < 1 + (potential ω).toReal)).mpr
    (hr.trans (le_add_of_nonneg_left zero_le_one))
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add,add_comm]
  exact sub_le_iff_le_add.mp (hm.trans (Nat.le_ceil _))

theorem level_moment (t : ℝ≥0) (c k : ℕ) :
    Integrable (fun ω => ((c:ℝ) + level ω)^k) (clocks t) := by
  have he := (integrable_toReal_iff measurable_potential.aemeasurable
    ((ae_lt_top measurable_potential (potential_finite t).ne).mono fun _ h => h.ne)).mpr (potential_finite t).ne
  apply (((integrable_const 1).add he).mul_const
    (exp ((c:ℝ)+1) * k.factorial)).mono' (by fun_prop)
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have h₁ : ((c:ℝ)+level ω)^k ≤ exp ((c:ℝ)+level ω) * k.factorial :=
    (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
      (pow_div_factorial_le_exp _ (by positivity) _)
  apply h₁.trans
  have hl : 0 ≤ log (1 + (potential ω).toReal) :=
    log_nonneg (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  have hl' : ((c:ℝ)+level ω) ≤ log (1+(potential ω).toReal) + ((c:ℝ)+1) := by
    unfold level
    linarith only [(Nat.ceil_lt_add_one hl)]
  apply (mul_le_mul_of_nonneg_right (exp_monotone hl') (Nat.cast_nonneg k.factorial)).trans
  rw [exp_add,exp_log (by positivity),mul_assoc]
  exact le_rfl

variable {L : ℕ} {ω : Slice} {p : Slices}

theorem Tame.finite (h : Tame L ω) (x : ℤ) : FiniteDepth ω x :=
  ⟨_,h.bound x⟩

theorem Tame.seed_le (h : Tame L ω) (x : ℤ) : seed x ω ≤ x.natAbs + L :=
  ciSup_le fun _ => (best_le_depth _ _).trans (h.bound _ _)

theorem Tame.count_le (h : Tame L ω) (x : ℤ) : count x ω ≤ x.natAbs + L := by
  have he : ∀ r : History, r.count x ≤ depth r x := by
    intro r
    induction r with
    | nil => simp [depth]
    | cons i r ih =>
      by_cases e : i = x
      · simp [depth,e]; omega
      · simpa [depth,e] using ih
  rw [count,cuts_length]
  exact (he _).trans (h.bound _ _)

theorem Tame.split (h : Tame L ω) (hp : Split ω p) : Tame L p.1 ∧ Tame L p.2 := by
  rw [← hp.eq] at h
  exact ⟨⟨hp.left,fun x B => (depth_mono (List.sublist_append_left _ _) x).trans (h.bound _ _)⟩,
    ⟨hp.right,fun x B => (depth_mono (List.sublist_append_right _ _) x).trans (h.bound _ _)⟩⟩

theorem Tame.score_bound {x y : ℤ} {k : ℕ} (h : Tame L ω)
    (hs : passageScore x y ω = ↑k) : (y-x).natAbs + k ≤ x.natAbs + L := by
  obtain ⟨B,w,hp,rfl,rfl⟩ := score_has_path hs
  exact (decision_bound _ _).trans (hp.le_depth.trans (h.bound x B))

theorem Tame.truncate (h : Tame L ω) (B : Box) : Tame L (slab (ω B)) :=
  ⟨slab_consistent _, fun x _ => (depth_mono (restrict_sublist _ _) _).trans (h.bound x B)⟩

variable {x y : ℤ} {B : Box}

theorem Tame.localize (h : Tame L ω)
    (hb : window 0 (2*x.natAbs + L) ⊆ B)
    {k : ℕ} (hp : (k : WithBot ℕ) ≤ passageScore x y ω) : Leg (ω B) x y k := by
  obtain ⟨A,hA⟩ := (Reversal.score_threshold (h.finite x)).mp hp
  obtain ⟨w,pw,e,s⟩ := hA.mono (h.consistent.sublist (Finset.subset_union_left (s₂ := B)))
  refine ⟨w,?_,e,s⟩
  rw [← h.consistent B (A ∪ B) Finset.subset_union_right]
  apply pw.localize
  intro i hi
  apply hb
  rw [mem_window] at hi ⊢
  have := pw.le_depth.trans (h.bound _ _)
  omega

theorem Tame.score_local (h : Tame L ω) {D : ℕ} (hx : 2*x.natAbs + L ≤ D) (y : ℤ) :
    passageScore x y ω = passageScore x y (slab (ω (window 0 D))) := by
  let B := window 0 D
  have he : slab (ω B) B = ω B := h.consistent B B (Finset.Subset.refl B)
  apply Reversal.threshold_ext
  intro k
  rw [Reversal.score_threshold ((h.truncate B).finite x)]
  constructor
  · intro hp
    refine ⟨B,?_⟩
    rw [he]
    apply h.localize _ hp
    intro i hi
    exact mem_window.mpr ((mem_window.mp hi).trans hx)
  · rintro ⟨A,hA⟩
    exact (Reversal.score_threshold (h.finite x)).mpr ⟨B,hA.mono (restrict_sublist _ _)⟩

theorem Tame.seed_local (h : Tame L ω) {D : ℕ} (hx : 2*x.natAbs + L ≤ D) :
    seed x ω = seed x (slab (ω (window 0 D))) := by
  let B := window 0 D
  apply le_antisymm
  · obtain ⟨A,w,pw,e⟩ := (h.finite x).attained
    have hp : (score w : WithBot ℕ) ≤ passageScore x (endpoint x w) ω :=
      (Reversal.score_threshold (h.finite x)).mpr ⟨A,w,pw,rfl,le_rfl⟩
    rw [h.score_local hx] at hp
    obtain ⟨C,q,pq,_,hs⟩ := (Reversal.score_threshold ((h.truncate B).finite x)).mp hp
    exact e.ge.trans (hs.trans (pq.le_best.trans (((h.truncate B).finite x).le_seed C)))
  · exact ciSup_le fun _ => (best_mono (restrict_sublist _ _) _).trans ((h.finite x).le_seed B)

end Marks

end Response

end
end KPZ
