module

public import KPZ.Panels.Omit
public import KPZ.Panels.Excess
public import KPZ.Panels.CutLength

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull

variable {ι : Type*} {S : Finset ι} {c : Setup} {X : ℤ → ℤ} {N T i j k : ℕ}
  {M : ℝ} {x y : Point} {v w : Vertex}

theorem cross_gap (h₁ : x ∈ segment c X i j) (h₂ : y ∈ segment c X j k) (M : ℝ) :
    speedGap M x y ≤ excess M (segment c X i j)+excess M (segment c X j k) := by
  have hx := segment_rows h₁
  have hy := segment_rows h₂
  have hj : i ≤ j := by omega
  have hk : j ≤ k := by omega
  have he := add_le_add (gap_le M h₁ (sample_mem hj le_rfl))
    (gap_le M (sample_mem le_rfl hk) h₂)
  apply le_trans _ he
  have h₃ : (x.1:ℝ) ≤ j := by exact_mod_cast hx.2
  have h₄ : (j:ℝ) ≤ y.1 := by exact_mod_cast hy.1
  simp only [speedGap,sample,Int.cast_natCast,abs_of_nonneg (sub_nonneg.mpr h₃),
    abs_of_nonneg (sub_nonneg.mpr h₄),abs_of_nonneg (sub_nonneg.mpr (h₃.trans h₄))]
  linarith only [abs_sub_le (y.2:ℝ) (atRow c X j) x.2]

theorem excess_join (h₁ : i ≤ j) (h₂ : j ≤ k) (c : Setup) (X : ℤ → ℤ) (M : ℝ) :
    excess M (segment c X i k) ≤
      excess M (segment c X i j)+excess M (segment c X j k) := by
  have hx := excess_nonneg M (segment c X i j)
  have hy := excess_nonneg M (segment c X j k)
  rw [segment_join h₁ h₂]
  apply excess_le (add_nonneg hx hy)
  intro x h y h'
  rcases Finset.mem_union.mp h with h|h <;> rcases Finset.mem_union.mp h' with h'|h'
  · exact (gap_le M h h').trans (le_add_of_nonneg_right hy)
  · exact cross_gap h h' M
  · rw [speedGap,abs_sub_comm,abs_sub_comm (y.1:ℝ)]
    exact cross_gap h' h M
  exact (gap_le M h h').trans (le_add_of_nonneg_left hx)

def prefixGap (c : Setup) (X : ℤ → ℤ) (M : ℝ) (N T i : ℕ) :=
  ∑ j ∈ Finset.range i,
    excess M (segment c X (endAt N T j) (endAt N T (j+1)))

theorem prefixGap_mono (c : Setup) (X : ℤ → ℤ) (M : ℝ) (N T : ℕ) :
    Monotone (prefixGap c X M N T) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold prefixGap
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (excess_nonneg _ _)

theorem prefixGap_total (c : Setup) (X : ℤ → ℤ) (M : ℝ) (N : ℕ) (ht : 0 < T) :
    prefixGap c X M N T (N/T+1) = totalExcess c X M N T := by
  apply Finset.sum_congr rfl
  intro j hj
  have h := (Nat.le_div_iff_mul_le ht).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [endAt,min_eq_left h]
  rfl

theorem prefixGap_diff (c : Setup) (X : ℤ → ℤ) (M : ℝ) (N T : ℕ) (h : i ≤ j) :
    excess M (segment c X (endAt N T i) (endAt N T j)) ≤
      prefixGap c X M N T j-prefixGap c X M N T i := by
  induction j,h using Nat.le_induction with
  | base => rw [sub_self]; exact excess_same _ _ _ _
  | succ j hij ih =>
    have hm : Monotone (endAt N T) := fun _ _ h =>
      min_le_min (Nat.mul_le_mul_right _ h) le_rfl
    apply (excess_join (hm hij) (hm (Nat.le_succ _)) c X M).trans
    rw [prefixGap,Finset.sum_range_succ]
    unfold prefixGap at ih ⊢
    linarith only [ih]

def Here (c : Setup) (X : ℤ → ℤ) (i j : ℕ) (v : Vertex) :=
  Through X v ∧ 2*layer c i ≤ v.height ∧ v.height ≤ 2*layer c j

def exactGap (c : Setup) (M : ℝ) (v w : Vertex) :=
  |Lower.space c w-Lower.space c v| - M*|Lower.time c w-Lower.time c v|

theorem Here.approx (h : Here c X i j v) :
    tileAt c X (before v) ∈ segment c X i j ∧
    |Lower.space c v-(tileAt c X (before v)).2| ≤ 2 ∧
    (tileAt c X (before v)).1 = c.row v := by
  have := before_bounds v
  obtain ⟨hv,hl,hu⟩ := h
  refine ⟨Finset.mem_image.mpr ⟨_,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩,
    ?_,(row_moment c v).symm⟩
  change |Lower.space c v-colPath c X (before v)| ≤ 2
  have hh : |(c.column v:ℝ)-colPath c X (before v)| ≤ 1 := by
    exact_mod_cast col_near c hv
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,Lower.space_bounds c v]

theorem exactGap_le (hm : 0 ≤ M) (hv : Here c X i j v) (hw : Here c X i j w) :
    exactGap c M v w ≤ excess M (segment c X i j)+4+M := by
  obtain ⟨hv',hv'',hv'''⟩ := hv.approx
  obtain ⟨hw',hw'',hw'''⟩ := hw.approx
  have hg := gap_le M hv' hw'
  rw [speedGap,hv''',hw'''] at hg
  have h₁ : |Lower.space c w-Lower.space c v| ≤
      |((tileAt c X (before w)).2:ℝ)-(tileAt c X (before v)).2| + 4 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hv'',abs_le.mp hw'',
      le_abs_self (((tileAt c X (before w)).2:ℝ)-(tileAt c X (before v)).2),
      neg_le_abs (((tileAt c X (before w)).2:ℝ)-(tileAt c X (before v)).2)]
  have h₂ : |(c.row w:ℝ)-c.row v| ≤ |Lower.time c w-Lower.time c v|+1 := by
    rw [abs_le]
    constructor <;> linarith only [Lower.time_bounds c v,Lower.time_bounds c w,
      le_abs_self (Lower.time c w-Lower.time c v),neg_le_abs (Lower.time c w-Lower.time c v)]
  unfold exactGap
  linarith only [hg,h₁,mul_le_mul_of_nonneg_left h₂ hm]

variable {l r : ι → ℕ}

theorem Overlap.card (h : Overlap S k l r) (hb : ∀ i ∈ S, l i ≤ r i ∧ r i ≤ N) :
    (S.card:ℝ) ≤ k*((N:ℝ)+1) := by
  have hg := h.sum (F := fun i => (i:ℝ)) (fun _ _ h => Nat.cast_le.mpr h)
    (by simp) (le_refl _) hb
  rw [Nat.cast_succ] at hg
  apply le_trans _ hg
  have he : (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
  rw [he]
  apply Finset.sum_le_sum
  intro i hi
  rw [Nat.cast_succ]
  linarith only [(Nat.cast_le (α := ℝ)).mpr (hb i hi).1]

theorem sum_exact_gap (hm : 0 ≤ M) (ht : 0 < T) (h : Overlap S k l r)
    (hb : ∀ i ∈ S, l i ≤ r i ∧ r i ≤ N/T) (v w : ι → Vertex)
    (hw : ∀ i ∈ S, Here c X (endAt N T (l i)) (endAt N T (r i+1)) (v i) ∧
      Here c X (endAt N T (l i)) (endAt N T (r i+1)) (w i)) :
    ∑ i ∈ S, exactGap c M (v i) (w i) ≤
      k*totalExcess c X M N T + (k:ℝ)*((N/T:ℕ)+1:ℝ)*(4+M) := by
  have hg := h.sum (prefixGap_mono c X M N T) (by simp [prefixGap])
    (prefixGap_total c X M N ht).le hb
  have hcard := mul_le_mul_of_nonneg_right (h.card hb) (show 0 ≤ 4+M by positivity)
  apply le_trans _ (add_le_add hg hcard)
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have he := exactGap_le hm (hw i hi).1 (hw i hi).2
  linarith only [he,prefixGap_diff c X M N T ((hb i hi).1.trans (Nat.le_succ _))]

theorem excess_exact (ι : Type*) {J P : ℕ} {U : Ultrafilter ℕ} {C : ℕ → Setup} {ε : ℝ}
    (hs : Spacing J P) (hk : 0 < k) (hm : 0 ≤ M)
    (hu : ∀ x ∈ attainable (U:Filter ℕ) C P, |x.1| ≤ M)
    (B r : ℕ → ℕ) (L : ℝ) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ), OnEvents (inputs (C n).Λ)
      (fun N ω => ∀ X a b, steps X → (atRow (C n) X 0).natAbs ≤ B n →
        Ends (C n) P (r n) ω X N a b →
        debit (C n) X ω b-debit (C n) X ω a ≤ L*N →
        ∀ (S : Finset ι) l u, Overlap S k l u → (∀ i ∈ S, l i ≤ u i ∧ u i ≤ N/T) →
        ∀ v w : ι → Vertex, (∀ i ∈ S,
          Here (C n) X (endAt N T (l i)) (endAt N T (u i+1)) (v i) ∧
          Here (C n) X (endAt N T (l i)) (endAt N T (u i+1)) (w i)) →
          ∑ i ∈ S, exactGap (C n) M (v i) (w i) ≤ ε*N) := by
  let δ := ε/(2*k)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ*(2*k) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [excess_events hs hm hu B (L+1) hd,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(4+M)/δ))] with T ht hT hT'
  filter_upwards [ht] with n hn
  apply hn.eventual_mono
  filter_upwards [payment_from_cuts (C n) P (r n) L,eventually_ge_atTop T] with N hp hN
  rintro ω hω X a b hx hx₀ ⟨ha,hb,hr,hr'⟩ hq S l u ho hsub v w hw
  have hg := hω X ⟨hx,hx₀,hp _ _ _ _ hx ha hb hr hr' hq⟩
  apply (sum_exact_gap hm hT ho hsub v w hw).trans
  have hc : (((N/T:ℕ):ℝ)+1)*T ≤ 2*N := by
    rw [add_mul,one_mul]
    exact_mod_cast (show N/T*T+T ≤ 2*N from by have := Nat.div_mul_le_self N T; omega)
  have h₁ := (div_le_iff₀ hd).mp hT'
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (k:ℝ)*(((N/T:ℕ):ℝ)+1) by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hc (show 0 ≤ δ*k by positivity)
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) k),
    congrArg (fun x : ℝ => x*N) he]

end
end KPZ.Panels
