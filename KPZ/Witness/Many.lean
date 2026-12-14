module

public import KPZ.Witness.Count
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

variable {X : Type*}

def plan (A : Label → Test X) : List Label → List ℕ → List (Test X)
  | z::l, k::m => List.replicate k (A z) ++ plan A l m
  | _, _ => []

def trim : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d, k::m => min d k :: trim (d-k) m

def Many (A : Label → Test X) (z : Label) (N d : ℕ) : Test X := fun a w =>
  ∃ (l : List Label) (m : List ℕ), l.length = N+1 ∧ l.head? = some z ∧
    l.IsChain Near ∧ m.length = N+1 ∧ d ≤ m.sum ∧ Ordered (plan A l m) a w

theorem trim_length (m : List ℕ) (d : ℕ) : (trim d m).length = m.length := by
  induction m generalizing d with
  | nil => rfl
  | cons k m ih => simp [trim,ih]

theorem trim_sum (m : List ℕ) (d : ℕ) : (trim d m).sum = min d m.sum := by
  induction m generalizing d with
  | nil => simp [trim]
  | cons k m ih => simp only [trim,List.sum_cons,ih]; omega

theorem plan_length (A : Label → Test X) {l : List Label} {m : List ℕ}
    (h : l.length = m.length) : (plan A l m).length = m.sum := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [plan]
  | cons z l ih =>
    cases m with
    | nil => simp at h
    | cons k m => simp [plan,ih (Nat.succ.inj h)]

theorem mem_plan {A : Label → Test X} {l : List Label} {m : List ℕ}
    {T : Test X} (h : T ∈ plan A l m) : ∃ x, T = A x := by
  induction l generalizing m with
  | nil => simp [plan] at h
  | cons z l ih =>
    cases m with
    | nil => simp [plan] at h
    | cons k m =>
      rw [plan,List.mem_append] at h
      rcases h with h|h
      · exact ⟨z,(List.mem_replicate.mp h).2⟩
      · exact ih h

theorem plan_trim (A : Label → Test X) (l : List Label) (m : List ℕ) (d : ℕ) :
    plan A l (trim d m) = (plan A l m).take d := by
  induction l generalizing m d with
  | nil => simp [plan]
  | cons z l ih =>
    cases m with
    | nil => simp [plan,trim]
    | cons k m =>
      rw [trim,plan,plan,List.take_append,List.take_replicate,List.length_replicate,ih]

theorem Ordered.take {S : List (Test X)} {a : ℕ} {w : List X}
    (h : Ordered S a w) (d : ℕ) : Ordered (S.take d) a w := by
  induction S generalizing a w d with
  | nil => simp [Ordered]
  | cons T S ih =>
    cases d with
    | zero => simp [Ordered]
    | succ d =>
      obtain ⟨u,v,e,hu,hv⟩ := h
      exact ⟨u,v,e,hu,ih hv d⟩

variable {A : Label → Test X} {a N d n : ℕ} {p : ℝ}

theorem many_subset (A : Label → Test X) (z : Label) (N d a : ℕ) :
    {w | Many A z N d a w} ⊆
      ⋃ q ∈ itineraries z N ×ˢ assignments N d, {w | Ordered (plan A q.1 q.2) a w} := by
  rintro w ⟨l,m,hl,hz,hc,hm,hd,ho⟩
  refine Set.mem_iUnion₂.mpr ⟨(l,trim d m),Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_itineraries.mpr ⟨hl,hz,hc⟩
  · exact mem_assignments.mpr ⟨(trim_length _ _).trans hm,(trim_sum _ _).trans (min_eq_left hd)⟩
  · change Ordered (plan A l (trim d m)) a w
    rw [plan_trim]
    exact ho.take d

variable [MeasurableSpace X] [Countable X] [DiscreteMeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ]

theorem many_le (z : Label) (N : ℕ) (hd : d ≤ N) (hp : 0 ≤ p)
    (hA : ∀ x, Extensible (A x)) (hP : ∀ x, (ticks μ n).real {w | A x a w} ≤ p) :
    (ticks μ n).real {w | Many A z N d a w} ≤ 196^N * p^d := by
  let S := itineraries z N ×ˢ assignments N d
  let E (q : List Label × List ℕ) := {w | Ordered (plan A q.1 q.2) a w}
  have hc : S.card ≤ 196^N := by
    rw [show 196 = 49*4 by decide,mul_pow]
    unfold S
    rw [Finset.card_product]
    exact (Nat.mul_le_mul (itineraries_card _ _) (assignments_card hd))
  have he (q : List Label × List ℕ) (hq : q ∈ S) : (ticks μ n).real (E q) ≤ p^d := by
    obtain ⟨hl,hm⟩ := Finset.mem_product.mp hq
    obtain ⟨hk,hs⟩ := mem_assignments.mp hm
    have hu := (plan_length A ((mem_itineraries.mp hl).1.trans hk.symm)).trans hs
    apply le_trans _ (congrArg (fun k : ℕ => p^k) hu).le
    apply ordered_le hp
    · intro T hT
      obtain ⟨x,rfl⟩ := mem_plan hT
      exact hA x
    · intro T hT
      obtain ⟨x,rfl⟩ := mem_plan hT
      exact hP x
  apply ((measureReal_mono (μ := ticks μ n) (many_subset A z N d a) (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le S E)).trans
  apply (Finset.sum_le_sum he).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hp _)

def countBound (p : ℝ) (N : ℕ) := (196 : ℝ)^N * p^(N/16)

theorem countBound_nonneg (hp : 0 ≤ p) (N : ℕ) : 0 ≤ countBound p N :=
  mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hp _)

theorem countBound_summable (hp : 0 ≤ p) (h : 196^16*p < 1) : Summable (countBound p) := by
  apply (Nat.divModEquiv 16).symm.summable_iff.mp
  have hg := summable_geometric_of_lt_one (show 0 ≤ 196^16*p by positivity) h
  have hf : Summable (fun i : Fin 16 => (196 : ℝ)^i.val) := Summable.of_finite
  apply (hg.mul_of_nonneg hf (fun k => by dsimp; positivity)
    (fun i => by dsimp; positivity)).congr
  rintro ⟨k,i⟩
  simp only [Function.comp_apply,Nat.divModEquiv_symm_apply,countBound,Nat.mul_comm k 16,
    Nat.mul_add_div (by decide : 0 < 16),Nat.div_eq_of_lt i.isLt,Nat.add_zero,pow_add,
    pow_mul,mul_pow]
  rw [mul_right_comm]

theorem many_tail (z : Label) (K : ℕ) (hp : 0 ≤ p) (h : 196^16*p < 1)
    (hA : ∀ x, Extensible (A x)) (hP : ∀ x, (ticks μ n).real {w | A x a w} ≤ p) :
    (ticks μ n).real {w | ∃ N ≥ K, Many A z N (N/16) a w} ≤
      ∑' k, countBound p (k+K) := by
  let E (m : ℕ) := {w | Many A z (m+K) ((m+K)/16) a w}
  have hsub : {w | ∃ N ≥ K, Many A z N (N/16) a w} ⊆ ⋃ m, E m := by
    rintro w ⟨N,hN,hw⟩
    refine Set.mem_iUnion.mpr ⟨N-K,?_⟩
    simpa [E,Nat.sub_add_cancel hN] using hw
  have hn := fun k : ℕ => countBound_nonneg hp (k+K)
  apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hn)
  rw [ENNReal.ofReal_tsum_of_nonneg hn ((summable_nat_add_iff _).mpr
    (countBound_summable hp h))]
  apply ((measure_mono hsub).trans (measure_iUnion_le E)).trans
  refine tsum_le_tsum fun k =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hn k)).mpr ?_
  exact many_le z _ (Nat.div_le_self _ _) hp hA hP

theorem few_witnesses {ε : ℝ} (hε : 0 < ε) (hp : 0 ≤ p) (h : 196^16*p < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ (n a : ℕ) (z : Label) (A : Label → Test X),
      (∀ x, Extensible (A x)) → (∀ x, (ticks μ n).real {w | A x a w} ≤ p) →
      (ticks μ n).real {w | ∃ N ≥ K, Many A z N (N/16) a w} < ε := by
  filter_upwards [(tendsto_sum_nat_add (countBound p)).eventually (gt_mem_nhds hε)]
    with K hK n a z A hA hP
  exact (many_tail z K hp h hA hP).trans_lt hK

end
end KPZ.Witness
