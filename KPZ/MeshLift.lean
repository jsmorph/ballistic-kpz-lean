module

public import KPZ.MeshCut
public import KPZ.Short.Endpoint
public import KPZ.Witness.Refine

@[expose] public section

namespace KPZ.Penalty

open MeasureTheory Real Filter Topology
open scoped NNReal Witness
noncomputable section

variable {n Λ : ℕ} {x : ℤ} {B : Box}

theorem bit_of_mem {ω : Slice} (hc : Consistent ω) (hx : x ∈ ω B) :
    bits ω x = true :=
  (bit_iff hc (Finset.mem_insert_self x B)).mpr
    ((hc.sublist (Finset.subset_insert x B)).mem hx)

theorem one_move (Λ : ℕ) {ω : Slice} (hc : Consistent ω)
    (hl : (ω B).length ≤ 1) {w : List Move} (hw : Path (ω B) x w) :
    ∃ a : Move, a.dest x = endpoint x w ∧ (score w:ℝ) ≤ pay Λ (bits ω) x a := by
  rcases w with _|⟨a,w⟩
  · exact ⟨.stay,rfl,by simpa [score] using pay_stay Λ (bits ω) x⟩
  have ht : w = [] := by
    have h := hw.length_le.trans hl
    simpa using h
  subst w
  have hx : x ∈ ω B := by
    generalize ω B = r at hw hl ⊢
    cases hw with
    | skip _ h =>
      have hh := h.length_le
      simp only [List.length_nil,List.length_cons] at hh hl
      omega
    | act => simp
  exact ⟨a,rfl,by simp [pay,bit_of_mem hc hx,score]⟩

theorem lift_history (Λ : ℕ) {ω : Fin n → Slice} (hc : ∀ i, Consistent (ω i))
    (hl : ∀ r ∈ slices ω B, r.length ≤ 1) {w : List Move} (hw : Path (collapse ω B) x w) :
    ∃ u : Word n, x + offset u = endpoint x w ∧ (score w:ℝ) ≤ reward Λ (layers ω) x u := by
  induction n generalizing x w with
  | zero =>
    simp [collapse,slices] at hw
    cases hw
    exact ⟨Fin.elim0,by simp [endpoint],by simp [score]⟩
  | succ n ih =>
    have he : slices ω B = ω 0 B :: slices (Fin.tail ω) B := by
      simp [slices,List.ofFn_succ,Fin.tail]
    rw [he,List.forall_mem_cons] at hl
    rw [collapse,he,List.flatten_cons] at hw
    obtain ⟨v,w,rfl,hv,hw⟩ := hw.split
    obtain ⟨a,ha,hs⟩ := one_move Λ (hc 0) hl.1 hv
    obtain ⟨u,hu,hr⟩ := ih (ω := Fin.tail ω) (fun j => hc j.succ) hl.2 hw
    refine ⟨Fin.cons a u,?_,?_⟩
    · rw [offset_succ,Fin.cons_zero,Fin.tail_cons,← add_assoc,← dest_zero,ha,hu,endpoint_append]
    rw [reward_succ,Fin.cons_zero,Fin.tail_cons,ha,score_append,Nat.cast_add]
    exact add_le_add hs hr

theorem gain_of_reaches (Λ : ℕ) {ω : Fin n → Slice} (hc : ∀ i, Consistent (ω i))
    (hl : ∀ r ∈ slices ω B, r.length ≤ 1) {d : ℝ}
    (hw : Short.reaches 0 x d (slices ω B).flatten) : d ≤ gain Λ (layers ω) 0 x := by
  obtain ⟨k,⟨w,hp,he,hs⟩,h⟩ := hw
  obtain ⟨u,hu,hr⟩ := lift_history Λ hc hl hp
  exact h.trans ((Nat.cast_le.mpr hs).trans (hr.trans (reward_le_gain Λ _ (hu.trans he))))


theorem refine_gain (hΛ : 0 < Λ) (n : ℕ) (B : Box) (x : ℤ) (d : ℝ) :
    (historyLaw B n).real {r | Short.reaches 0 x d r} ≤
      (law Λ (n*Λ^10)).real {z | d ≤ gain Λ z 0 x} + n*(B.card:ℝ)^2 / (Λ:ℝ)^10 := by
  let E := {r | Short.reaches 0 x d r}
  have h := Witness.refine_bound B n (Λ^10) (by positivity) E
  rw [Nat.cast_pow,Nat.cast_pow] at h
  apply h.trans
  apply add_le_add_left
  have hm : MeasurableSet {z : Block (n*Λ^10) | d ≤ gain Λ z 0 x} :=
    measurableSet_le measurable_const (measurable_gain Λ _ 0 x)
  rw [← (grid_slices ((Λ:ℝ≥0)^10)⁻¹ (n*Λ^10) B).measureReal_preimage
      (s := {rs | (∀ r ∈ rs, r.length ≤ 1) ∧ rs.flatten ∈ E})
      MeasurableSet.of_discrete.nullMeasurableSet,
    ← (bits_law Λ (n*Λ^10)).measureReal_preimage hm.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [grid_consistent (tau Λ) (n*Λ^10)] with ω hc
  intro hw
  exact gain_of_reaches Λ hc hw.1 hw.2

theorem gain_failure (hΛ : 0 < Λ) {q C d : ℝ} (hx : |(x:ℝ)| ≤ q*n)
    (hd : d + C*shapeError n ≤ scoreShape x n) :
    (law Λ (n*Λ^10)).real {z | gain Λ z 0 x < d} ≤
      (clocks n).real (interiorFailure q n C) + exp (-(n:ℝ)) +
        n*(20*n+1:ℝ)^2 / (Λ:ℝ)^10 := by
  let B := window 0 (10*n)
  have he : d + C*shapeError n ≤ scoreShape ((x-0:ℤ):ℝ) n := by simpa
  have hr := Short.reaches_bound (by simpa using hx) he
  have hf := refine_gain hΛ n B x d
  have hcard : (B.card:ℝ) = 20*n+1 := by
    rw [show B = window 0 (10*n) by rfl,window_card]
    push_cast
    ring
  have hm : MeasurableSet {z : Block (n*Λ^10) | d ≤ gain Λ z 0 x} :=
    measurableSet_le measurable_const (measurable_gain Λ _ 0 x)
  rw [show {z : Block (n*Λ^10) | gain Λ z 0 x < d} = {z | d ≤ gain Λ z 0 x}ᶜ by
    ext; simp,probReal_compl_eq_one_sub hm]
  rw [show {r | ¬Short.reaches 0 x d r} = {r | Short.reaches 0 x d r}ᶜ by rfl,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hr
  rw [hcard] at hf
  unfold B at hf
  linarith


theorem good_block {q : ℝ} (hq : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Λ : ℕ in atTop, ∀ x : ℤ, |(x:ℝ)| ≤ q*Λ →
      (law Λ (Λ*Λ^10)).real {z | gain Λ z 0 x < scoreShape x Λ - C*shapeError Λ} ≤
        (C+442)/(Λ:ℝ)^3 := by
  obtain ⟨C,hC,h⟩ := interior_scores hq (by norm_num : (0:ℝ) < 3)
  refine ⟨C,hC,?_⟩
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop 2),he.eventually_le_const zero_lt_one]
    with Λ hΛ he x hx
  have hp : 0 < (Λ:ℝ) := by linarith
  have hn : 0 < Λ := by exact_mod_cast hp
  have h₁ := h Λ (by simpa only [NNReal.coe_natCast] using hΛ)
  rw [NNReal.coe_natCast,rpow_neg hp.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast,
    ← div_eq_mul_inv] at h₁
  have h₂ : exp (-(Λ:ℝ)) ≤ 1/(Λ:ℝ)^3 := by
    rw [le_div_iff₀ (by positivity),mul_comm]; exact he
  have h₃ : (Λ:ℝ)*(20*Λ+1)^2 / (Λ:ℝ)^10 ≤ 441/(Λ:ℝ)^3 := by
    have hc : 20*(Λ:ℝ)+1 ≤ 21*Λ := by linarith
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hc 2) hp.le) (by positivity))
    have h₄ := one_le_pow₀ (show (1:ℝ) ≤ Λ by linarith) (n := 4)
    field_simp
    linarith
  refine (gain_failure hn hx (C := C) (d := scoreShape x Λ - C*shapeError Λ) (by linarith)).trans ?_
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans
  exact le_of_eq (by ring)

end
end KPZ.Penalty
