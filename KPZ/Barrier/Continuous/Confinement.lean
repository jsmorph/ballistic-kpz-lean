module

public import KPZ.Barrier.PanelProbability
public import KPZ.Barrier.Rates

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Set Real
noncomputable section

variable {t τ : ℝ≥0} {n : ℕ} {S U : Set ℤ} {ω : Sample n}
  {D : Box} {x y : ℤ} {p : List ℕ} {r s R : ℝ}

variable {P : Track} {j : ℕ}

def region (R : ℝ) (n : ℕ) := band 0 ((R+20)*n)

private theorem walk_to (hp : Trip D (fun i => ω i D) P) (hj : j ≤ n) :
    ∃ w, Path (slab 0 j ω D) (P.site 0) w ∧ endpoint (P.site 0) w = P.site j := by
  induction j with
  | zero => exact ⟨[],by rw [slab_zero];exact .nil _,rfl⟩
  | succ j ih =>
    obtain ⟨p,hr,he⟩ := ih (by omega)
    obtain ⟨_,⟨q,hq,he',_⟩,_⟩ := hp.2 ⟨j,hj⟩
    rw [slab_succ (Nat.zero_le j) hj]
    exact ⟨p++q,hr.append (by rw [he]; exact hq),by rw [endpoint_append,he]; exact he'⟩

private theorem depth_le {w : List Move} (hd : Decision (20*n) x (slab 0 n ω))
    (hj : j ≤ n) (hp : Path (slab 0 j ω D) x w) : (w.length : ℝ) ≤ 20*n := by
  have hs : (slab 0 j ω D).Sublist (slab 0 n ω D) := by
    rw [slab_add (Nat.zero_le _) hj le_rfl]
    exact List.sublist_append_left _ _
  exact (Nat.cast_le.mpr (hp.le_depth.trans (depth_mono hs _))).trans (hd _)

private theorem position {w : List Move} (hs : x ∈ band 0 (R*n))
    (he : endpoint x w = y) : |(y:ℝ)| ≤ R*n + w.length := by
  have h : (y-x).natAbs ≤ w.length := by
    rw [← he]
    exact (Nat.le_add_right _ _).trans (decision_bound _ _)
  rw [← Nat.cast_le (α := ℝ),cast_abs_int,Int.cast_sub] at h
  rw [mem_band,sub_zero] at hs
  linarith only [h,hs,abs_sub_abs_le_abs_sub (y:ℝ) x]

private theorem confined (h : Trip D (fun i => ω i D) P) (hc : Coherent ω)
    (hd : Decision (20*n) (P.site 0) (slab 0 n ω)) (hs : P.site 0 ∈ band 0 (R*n)) :
    Trip (region R n) (fun i => ω i (region R n)) P := by
  constructor
  · intro i hi
    obtain ⟨w,hw,he⟩ := walk_to h hi
    rw [region,mem_band,sub_zero]
    linarith only [position hs he,depth_le hd hi hw]
  intro i
  obtain ⟨w,hw,he⟩ := walk_to h i.isLt.le
  obtain ⟨k,⟨p,hp,he',hs'⟩,hk⟩ := h.2 i
  have hp' : Path (slab 0 (i.val+1) ω D) (P.site 0) (w++p) := by
    rw [slab_succ (Nat.zero_le _) i.isLt]
    exact hw.append (by rw [he]; exact hp)
  have hu := depth_le hd i.isLt hp'
  rw [List.length_append,Nat.cast_add] at hu
  have hf : window (P.site i) p.length ⊆ region R n := by
    intro z hz
    have hv := window_dist hz
    rw [dist] at hv
    rw [region,mem_band,sub_zero]
    linarith only [position hs he,hu,hv,abs_sub_abs_le_abs_sub (z:ℝ) (P.site i)]
  have hl := path_view (hc i) hp hf
  rw [he'] at hl
  exact ⟨k,Reversal.leg_mono hl hs',hk⟩

def Free (B : Box) (ω : Sample n) :=
  ∀ x ∈ B, Decision (20*n) x (slab 0 n ω)

theorem free_prob (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ≥0, τ ≤ 1 → ∀ B : Box, B ⊆ band 0 (R*n) →
      (grid τ n).real {ω | ¬Free B ω} ≤ exp (-(n:ℝ)/2) := by
  filter_upwards [polynomial_decay (a := 1) zero_lt_one (d := 1/2) (by norm_num)
    (2*R+1) 1 0,eventually_ge_atTop 1] with n he hn τ hτ B hB
  rw [pow_one,rpow_one,pow_zero,div_one] at he
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hslab : MeasurePreserving (slab 0 n) (grid τ n) (clocks (n*τ)) := by
    change MeasurePreserving (collapse ∘ part 0 (n-0)) (grid τ n) (clocks (n*τ))
    simpa only [Nat.sub_zero] using
      ((collapse_grid τ (n-0)).comp (part_grid τ (show 0+(n-0) ≤ n by omega)))
  let F (x : ℤ) := {ω : Sample n | ¬Decision (20*n) x (slab 0 n ω)}
  have hF (x : ℤ) : (grid τ n).real (F x) ≤ exp (-(n:ℝ)) := by
    apply le_trans _ ((pull_bound hslab _).trans (decision_bound_prob (n*τ) n x))
    refine measureReal_mono (fun ω hw hd => hw fun B => (hd B).trans ?_) (measure_ne_top _ _)
    rw [NNReal.coe_mul,NNReal.coe_natCast]
    have hτ' : (τ:ℝ) ≤ 1 := by exact_mod_cast hτ
    linarith only [mul_le_of_le_one_right (Nat.cast_nonneg n) hτ']
  have hc : (B.card:ℝ) ≤ (2*R+1)*n := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hB)).trans ?_
    exact (card_band 0 (mul_nonneg hR (Nat.cast_nonneg _))).trans (by linarith)
  have hh : {ω : Sample n | ¬Free B ω} ⊆ ⋃ x ∈ B, F x := by
    intro ω h
    by_contra hh
    exact h fun x hx => by_contra fun hu => hh (mem_iUnion₂.mpr ⟨x,hx,hu⟩)
  refine (measureReal_mono hh (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  apply (Finset.sum_le_sum fun x _ => hF x).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans ?_
  calc
    _ = ((2*R+1)*n * exp (-(1/2)*(n:ℝ))) * exp (-(n:ℝ)/2) := by
      rw [mul_assoc _ (exp _) (exp _),← exp_add]
      ring_nf
    _ ≤ _ := mul_le_of_le_one_left (exp_pos _).le he

theorem restrict_passage (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ≥0, τ ≤ 1 → ∀ B : Box, B ⊆ band 0 (R*n) → ∀ U : Set ℤ, ∀ r : ℝ,
      (grid τ n).real {ω | ¬Crossing (region R n) ω B U r} ≤
        (grid τ n).real {ω | ¬Passage ω B U r} + exp (-(n:ℝ)/2) := by
  filter_upwards [free_prob hR] with n he τ hτ B hB U r
  refine le_trans (b := (grid τ n).real ({ω | ¬Passage ω B U r} ∪ {ω | ¬Free B ω})) ?_
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (he τ hτ B hB)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [coherent_ae τ n] with ω hc hω
  by_cases hp : Passage ω B U r
  · refine Or.inr fun hf => ?_
    obtain ⟨D,P,ht,hx,hy,hl⟩ := hp
    exact hω ⟨P,confined ht hc (hf _ hx) (hB hx),hx,hy,hl⟩
  exact Or.inl hp

end

end KPZ.Barrier.RealTime
