module

public import KPZ.Packing.Block
public import KPZ.Records.Coarse

@[expose] public section

namespace KPZ.Packing

open MeasureTheory Filter Topology Records
open scoped NNReal ENNReal Witness
noncomputable section

def starts (L j : ℕ) :=
  (Finset.range (20*16^j)).filter fun a => mesh L j*a + mesh L j ≤ 5*L

def Level (c b C : ℝ) (k L j : ℕ) (rs : List History) : Prop :=
  ∀ i, mesh L j ∣ i → i+mesh L j ≤ rs.length →
    Connector (c+b*i) b (2^k) (C*(j:ℝ)^2*width k j) (mesh L j)
      ((rs.drop i).take (mesh L j))

variable {b K p : ℝ} {k₀ k j D L : ℕ}

theorem start_mem (h : Ready b K p k₀ k L) (hl : j ≤ last k L) {a : ℕ}
    (ha : mesh L j*a + mesh L j ≤ 5*L) : a ∈ starts L j := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,ha⟩
  apply Nat.lt_of_mul_lt_mul_right (a := mesh L j)
  have hu := h.mesh_lower hl
  rw [mul_assoc] at hu
  rw [mul_comm a,mul_assoc]
  omega

theorem level_estimate (hb : |b| < 1) (hK : 0 ≤ K) (hp : p < 1)
    (hD : 1 ≤ D) (hD' : 41 ≤ (directSpeed b - |b|)*D)
    (hk : 8 ≤ k) (hd : DirectScale b k) (h : Ready b K p k₀ k L)
    (hj : 1 ≤ j) (hj' : (1-p)^j ≤ 1/64) (hl : j ≤ last k L) (c : ℝ) :
    ∀ᶠ B : Box in atTop, (grid 1 (5*L)).real
      {ω | ¬Level c b (coefficient K D) k L j (slices ω B)} ≤ 20*errorFactor*(1/2)^j := by
  let E := fun a : ℕ => fun B : Box => {ω : Fin (5*L) → Slice |
    ¬Connector (c+b*(↑(mesh L j*a:ℕ):ℝ)) b (2^k)
      (coefficient K D * (j:ℝ)^2 * width k j) (mesh L j)
      (((slices ω B).drop (mesh L j*a)).take (mesh L j))}
  have hu : ∀ᶠ B : Box in atTop, (grid 1 (5*L)).real
      {ω | ¬Level c b (coefficient K D) k L j (slices ω B)}
      ≤ (starts L j).card * (errorFactor/32^j) := by
    apply aggregate_const _ _ E
    · intro B ω hω
      change ¬Level _ _ _ _ _ _ _ at hω
      unfold Level at hω
      push Not at hω
      obtain ⟨i,⟨a,rfl⟩,ha,hf⟩ := hω
      rw [slices_length] at ha
      exact Set.mem_iUnion₂.mpr ⟨a,start_mem h hl ha,hf⟩
    · intro a ha
      exact part_estimate (Finset.mem_filter.mp ha).2
        (connector_estimate hb hK hp hD hD' hk hd h hj hj' hl _)
  filter_upwards [hu] with B hB
  have hc : ((starts L j).card : ℝ) ≤ 20*16^j := by
    have hn : (starts L j).card ≤ 20*16^j :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact_mod_cast hn
  apply hB.trans
  apply (mul_le_mul_of_nonneg_right hc (by unfold errorFactor; positivity)).trans_eq
  rw [show (1:ℝ)/2 = 16/32 by norm_num,div_pow]
  ring

theorem mesh_estimate (hb : |b| < 1) (hK : 0 ≤ K) (hp : p < 1)
    (hD : 1 ≤ D) (hD' : 41 ≤ (directSpeed b - |b|)*D)
    (hk : 8 ≤ k) (hd : DirectScale b k) (h : Ready b K p k₀ k L)
    (J : ℕ) (hJ : ∀ j ≥ J, 1 ≤ j ∧ (1-p)^j ≤ 1/64) (c : ℝ) :
    ∀ᶠ B : Box in atTop, (grid 1 (5*L)).real
      {ω | ¬MeshGood c b (coefficient K D) k L J (slices ω B)} ≤ 40*errorFactor*(1/2)^J := by
  let E := fun j : ℕ => fun B : Box => {ω : Fin (5*L) → Slice |
    ¬Level c b (coefficient K D) k L j (slices ω B)}
  let u := fun j : ℕ => 20*errorFactor*(1/2)^j
  have hu : ∀ᶠ B : Box in atTop, (grid 1 (5*L)).real
      {ω | ¬MeshGood c b (coefficient K D) k L J (slices ω B)}
      ≤ ∑ j ∈ Finset.Ico J (last k L+1), u j := by
    apply aggregate _ _ E
    · intro B ω hω
      by_contra hn
      apply hω
      intro j hj hl
      exact by_contra fun he => hn (Set.mem_iUnion₂.mpr
        ⟨j,Finset.mem_Ico.mpr ⟨hj,Nat.lt_succ_of_le hl⟩,he⟩)
    · intro j hj
      obtain ⟨ha,hb'⟩ := Finset.mem_Ico.mp hj
      obtain ⟨h₁,h₂⟩ := hJ j ha
      exact level_estimate hb hK hp hD hD' hk hd h h₁ h₂ (Nat.le_of_lt_succ hb') c
  filter_upwards [hu] with B hB
  apply hB.trans
  rcases le_total J (last k L+1) with hl|hl
  · unfold u
    rw [← Finset.mul_sum,geom_sum_Ico (show (1:ℝ)/2 ≠ 1 by norm_num) hl]
    have : 0 ≤ errorFactor*(1/2)^(last k L+1) := by unfold errorFactor; positivity
    rw [div_eq_mul_inv _ ((1:ℝ)/2-1),show ((1:ℝ)/2-1)⁻¹ = -2 by norm_num]
    linarith
  · rw [Finset.Ico_eq_empty_of_le hl,Finset.sum_empty]
    unfold errorFactor
    positivity

theorem mesh_good (hb : |b| < 1) (hK : 100 ≤ K) (hp : 0 < p) (hp' : p < 1) :
    MeshEstimate b K p := by
  have hd := sub_pos.mpr (abs_lt_directSpeed hb)
  obtain ⟨D,hD⟩ := exists_nat_gt (41/(directSpeed b - |b|))
  have h₁ : 1 ≤ D := by
    have h : 0 < (D:ℝ) := lt_trans (by positivity) hD
    exact_mod_cast h
  have h₂ : 41 ≤ (directSpeed b - |b|)*D := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hd).mp hD).le
  refine ⟨coefficient K D,by unfold coefficient; linarith [Nat.cast_nonneg (α := ℝ) D],?_⟩
  intro q hq
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp'.le)
    (sub_lt_self 1 hp)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (ht.eventually_le_const (by norm_num : (0:ℝ) < 1/64)))
  have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2)
    (by norm_num)).const_mul (40*errorFactor)
  rw [mul_zero] at hs
  filter_upwards [eventually_ge_atTop N,hs.eventually_le_const hq] with J hJ hq'
  filter_upwards [eventually_ge_atTop 8,eventually_direct hb] with k hk hdir k₀ L h c
  filter_upwards [mesh_estimate hb (by linarith) hp' h₁ h₂ hk hdir h J
    (fun j hj => hN j (hJ.trans hj)) c] with B hB
  exact hB.trans hq'

end
end KPZ.Packing
