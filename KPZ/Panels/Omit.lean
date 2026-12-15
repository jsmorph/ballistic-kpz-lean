module

public import KPZ.Panels.LongPrice

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull KPZ.Lattice

variable {ι : Type*} {S : Finset ι} {a b : ι → Marked} {c : Setup} {k J P N : ℕ}
  {X : ℤ → ℤ} {ω : Inputs} {Z f κ : ℝ}

def Overlap (S : Finset ι) (k : ℕ) (l r : ι → ℕ) :=
  ∀ t, (S.filter fun i => l i ≤ t ∧ t ≤ r i).card ≤ k

theorem Overlap.sum {l r : ι → ℕ} (h : Overlap S k l r) {F : ℕ → ℝ}
    (hm : Monotone F) (h₀ : F 0 = 0) (h₁ : F (N+1) ≤ Z)
    (hb : ∀ i ∈ S, l i ≤ r i ∧ r i ≤ N) :
    ∑ i ∈ S, (F (r i+1)-F (l i)) ≤ k*Z := by
  have eq (i) (hi : i ∈ S) : F (r i+1)-F (l i) =
      ∑ t ∈ Finset.range (N+1), if l i ≤ t ∧ t ≤ r i then F (t+1)-F t else 0 := by
    obtain ⟨hl,hr⟩ := hb i hi
    rw [← Finset.sum_filter,← Finset.sum_Ico_sub F (hl.trans (Nat.le_succ _))]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [Finset.mem_filter,Finset.mem_Ico,Finset.mem_range]
    omega
  rw [Finset.sum_congr rfl eq,Finset.sum_comm]
  calc
    _ ≤ ∑ t ∈ Finset.range (N+1), k*(F (t+1)-F t) := by
      apply Finset.sum_le_sum
      intro t _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h t))
        (sub_nonneg.mpr (hm (Nat.le_succ _)))
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_range_sub,h₀,sub_zero]
      exact mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)

def timeUsed (c : Setup) (S : Finset ι) (a b : ι → Marked) :=
  ∑ i ∈ S, ((index c (b i):ℝ)+1-index c (a i))

def negativeSum (c : Setup) (X : ℤ → ℤ) (ω : Inputs) (S : Finset ι) (a b : ι → Marked) :=
  ∑ i ∈ S, max 0 (debit c X ω (a i)-debit c X ω (b i))

def Family (c : Setup) (P : ℕ) (ω : Inputs) (X : ℤ → ℤ) (N k : ℕ)
    (S : Finset ι) (a b : ι → Marked) :=
  (∀ i ∈ S, Active c P ω X N (a i) ∧ Active c P ω X N (b i) ∧
    (a i).point.height ≤ (b i).point.height) ∧
  Overlap S k (index c ∘ a) (index c ∘ b)

theorem Family.bound (h : Family c P ω X N k S a b) (hb : Budget c P ω X N κ f Z)
    (hκ : 0 ≤ κ) (hf : 0 ≤ f) :
    negativeSum c X ω S a b ≤ f*timeUsed c S a b+k*Z := by
  obtain ⟨F,hm,h₀,h₁,hF⟩ := hb
  have hi (i) (hi : i ∈ S) : index c (a i) ≤ index c (b i) ∧ index c (b i) ≤ N := by
    obtain ⟨ha,hb,ht⟩ := h.1 i hi
    exact ⟨Int.ofNat_le.mp (by rw [ha.row,hb.row]; exact c.row_mono ht),hb.le⟩
  have hs := h.2.sum hm h₀ h₁ hi
  unfold negativeSum timeUsed
  apply le_trans _ (add_le_add le_rfl hs)
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi'
  obtain ⟨ha,hb,ht⟩ := h.1 i hi'
  have hv := (hi i hi').1
  simp only [Function.comp_apply]
  apply max_le
  · exact add_nonneg (mul_nonneg hf (sub_nonneg.mpr
      ((Nat.cast_le.mpr hv).trans (le_add_of_nonneg_right zero_le_one))))
      (sub_nonneg.mpr (hm (hv.trans (Nat.le_succ _))))
  linarith only [hF _ _ ha hb ht,mul_nonneg hκ
    (show 0 ≤ travel c (a i) (b i) from abs_nonneg _)]

variable {U : Ultrafilter ℕ} {C : ℕ → Setup} {D : ℕ} {ε η : ℝ}

theorem omitted_uniform (ι : Type*) (hs : Spacing J P) (C : ℕ → Setup) (U : Ultrafilter ℕ)
    (hk : 0 < k) (hD : 0 < D) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ A : ℝ in atTop, ∃ α > (0:ℝ), ∀ᶠ n in (U:Filter ℕ),
      OnEvents (inputs (C n).Λ) (fun N ω => ∀ X, steps X →
        Tour 0 (D*N) (cells (C n) X N (4*J)) →
        highSavings (C n) P A ω (cells (C n) X N (4*J)) ≤ δ*N →
        ∀ (S : Finset ι) a b, Family (C n) P ω X N k S a b →
          timeUsed (C n) S a b ≤ α*N → negativeSum (C n) X ω S a b ≤ ε*N) := by
  let δ := ε/(2*k*(D+19))
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ*(2*k*(D+19)) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨δ,hd,?_⟩
  filter_upwards [field_bound hs (zero_support (F := (U:Filter ℕ)) (C := C))
    le_rfl hd] with A ha
  obtain ⟨f,hf,hg⟩ := ha
  let α := ε/(2*(f+1))
  have hα : 0 < α := by unfold α; positivity
  have hα' : α*(2*(f+1)) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨α,hα,?_⟩
  filter_upwards [hg] with n hn
  apply hn.eventual_mono
  filter_upwards [eventually_gt_atTop 0] with N hN
  intro ω hω X hx ht hy S a b hb hu
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ := hω _ (Nat.le_mul_of_pos_left N hD) X N hx ht
  have h₂ := hb.bound h₁ le_rfl hf
  rw [Nat.cast_mul] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left hu hf,
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) k),
    congrArg (fun x : ℝ => x*N) he,congrArg (fun x : ℝ => x*N) hα',
    mul_le_mul_of_nonneg_left hn' (show 0 ≤ δ*k by positivity),
    mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) N)]

theorem omitted (ι : Type*) (hs : Spacing J P) (hk : 0 < k) (hD : 0 < D)
    (X : ℕ → ℕ → Inputs → ℤ → ℤ)
    (he : ∀ η > (0:ℝ), ∀ᶠ n in (U:Filter ℕ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ¬ (steps (X n N ω) ∧
        Tour 0 (D*N) (cells (C n) (X n N ω) N (4*J)))} ≤ η)
    (ht : Trace.SmallTail (U:Filter ℕ) (fun n => inputs (C n).Λ)
      (fun n => (C n).saving P (radius P))
      (fun n N ω => trace (C n) (X n N ω) N (4*J)))
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ α > (0:ℝ), ∀ᶠ n in (U:Filter ℕ), ∀ᶠ N : ℕ in atTop,
      (inputs (C n).Λ).real {ω | ¬ ∀ (S : Finset ι) a b,
        Family (C n) P ω (X n N ω) N k S a b → timeUsed (C n) S a b ≤ α*N →
          negativeSum (C n) (X n N ω) ω S a b ≤ ε*N} ≤ η := by
  obtain ⟨δ,hd,hδ⟩ := omitted_uniform ι hs C U hk hD hε
  have hp : 0 < η/3 := by positivity
  obtain ⟨A,⟨α,hα,hA⟩,hA'⟩ := (hδ.and (ht δ hd (η/3) hp)).exists
  refine ⟨α,hα,?_⟩
  filter_upwards [hA,hA',he _ hp] with n hn hn' hn''
  filter_upwards [hn.measure hp,hn',hn''] with N hN hN' hN''
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hN
      ((measureReal_union_le _ _).trans (add_le_add hN' hN''))).trans_eq (by ring)))
  intro ω hω
  by_contra hv
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_lt] at hv
  exact hω (hv.1 _ hv.2.2.1 hv.2.2.2 (by rw [trace_sum]; exact hv.2.1))

end
end KPZ.Panels
