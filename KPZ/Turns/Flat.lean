module

public import KPZ.Turns.Edge

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

structure Flat (α : ℝ) extends Setup α where
  l : Filter ℕ
  ne : l.NeBot
  large : l ≤ atTop
  touch : ∀ᶠ i : ℕ in l, Touch α i
  before : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in l, ∃ j : ℕ,
    price α i ≤ ε*price α j ∧ angle α j ≤ (1+ε)*angle α i
  after : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in l, ∃ j : ℕ,
    price α j ≤ ε*price α i ∧ (1-ε)*angle α i ≤ angle α j

theorem flat_of_failure (A : Setup α) (h : ¬ Contact.Turns α) : Nonempty (Flat α) := by
  unfold Contact.Turns at h
  push Not at h
  have hh : ∀ j : ℕ, ∃ i : ℕ, j ≤ i ∧ Touch α i ∧
      angle α (i-(j+1)) < (1+1/((j:ℝ)+1))*angle α (i+(j+1)) := by
    intro j
    exact frequently_atTop.1 (h _ _ (Nat.succ_pos j) (by positivity)) j
  choose f hf hf' hv using hh
  let l := Filter.map f atTop
  have hl : l ≤ atTop := tendsto_atTop_mono hf tendsto_id
  have ha := angle_anti (A.half.trans (by norm_num))
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in l, ∃ k : ℕ, k ≤ i ∧
      (∀ r : ℕ, price α (r+k) ≤ ε*price α r) ∧
      angle α (i-k) ≤ (1+ε)*angle α (i+k) := by
    intro ε hε
    obtain ⟨k,hk⟩ := (A.price_small hε).exists
    rw [show l = Filter.map f atTop from rfl,eventually_map]
    filter_upwards [eventually_ge_atTop k,tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (1/ε)] with j hj hj'
    refine ⟨k,hj.trans (hf _),hk,?_⟩
    apply (ha (Nat.sub_le_sub_left (by omega : k ≤ j+1) (f j))).trans
    apply (hv _).le.trans
    have he : 1/((j:ℝ)+1) ≤ ε := by
      rw [div_le_iff₀' (by positivity)]
      linarith only [(div_le_iff₀ hε).mp hj',hε]
    exact mul_le_mul (by linarith) (ha (by omega)) (angle_pos _ _).le (by positivity)
  refine ⟨⟨A,l,by unfold l; infer_instance,hl,eventually_map.2 (Eventually.of_forall hf'),?_,?_⟩⟩
  · intro ε hε
    filter_upwards [hu ε hε] with i hi
    obtain ⟨k,hk,ht,hv⟩ := hi
    refine ⟨i-k,by simpa only [Nat.sub_add_cancel hk] using ht (i-k),?_⟩
    exact hv.trans (mul_le_mul_of_nonneg_left (ha (by omega)) (by positivity))
  intro ε hε
  filter_upwards [hu ε hε] with i hi
  obtain ⟨k,hk,ht,hv⟩ := hi
  refine ⟨i+k,ht i,?_⟩
  have h₁ := ha (Nat.sub_le i k)
  have h₂ := ha (Nat.le_add_right i k)
  linarith only [hv,h₁,mul_le_mul_of_nonneg_left h₂ hε.le]

namespace Flat

variable (F : Flat α)

theorem eventually {P : ℕ → Prop} (h : ∀ᶠ i : ℕ in atTop, P i) :
    ∀ᶠ i : ℕ in F.l, P i := h.filter_mono F.large

theorem edge_speed {P ε : ℝ} (hP : 0 < P) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in F.l,
      speed+(P*amplitude α i/Dyad.radius α i)*angle α i-ε*price α i ≤
        tiltSpeed (P*amplitude α i/Dyad.radius α i) := by
  let δ := ε/(1+P)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [F.after δ hδ] with i hi
  obtain ⟨j,hj,hv⟩ := hi
  let p := P*amplitude α i/Dyad.radius α i
  have hp : 0 < p := div_pos (mul_pos hP (amplitude_pos _ _)) (Dyad.radius_pos _ _)
  have he : p*angle α i = P*price α i := by
    unfold p Dyad.radius price
    have hh := angle_pos α i
    field_simp
  have hc := (loss_width_le (price_pos α j).le).trans hj
  change speed-profile (angle α j) ≤ δ*price α i at hc
  change speed+p*angle α i-ε*price α i ≤ tiltSpeed p
  rw [tiltSpeed_eq]
  apply le_trans _ (le_dual _ (show |angle α j| ≤ 1 by
    rw [abs_of_pos (angle_pos _ _)]
    exact angle_one _ _))
  have hδ' : δ*(1+P) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [hc,mul_le_mul_of_nonneg_left hv hp.le,
    congrArg (δ * ·) he,congrArg (· * price α i) hδ']

end Flat

end
end KPZ.Turns
