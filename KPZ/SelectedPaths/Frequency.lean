module

public import KPZ.SelectedPaths.Speed

@[expose] public section

namespace KPZ.SelectedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω : Inputs} {u M a ε δ H p K : ℝ}
  {U : Ultrafilter ℕ} {C : ℕ → Setup}

def bad (c : Setup) (P T : ℕ) (a u δ K r : ℝ) : Set Inputs :=
  {ω | ¬Reached c P T a δ u (r+3*(δ*T)) ω} ∪
  {ω | ¬Reached c P T a δ u (r+8*(δ*T)) ω} ∪
  {ω | K*T < c.residual P (start T u (r+8*(δ*T))) ω -
    c.residual P (finishAt T u (r+3*(δ*T))) ω}

theorem bad_tail (ht : 32000 ≤ T) (hu : 0 ≤ u) (hu' : u ≤ 2)
    (hδ : δ ≤ 1/16) (hd : 0 < δ) (hL : 16 ≤ δ*T)
    (hr : (inputs c.Λ).real {ω | ¬Realize.Reaches c P (2*T) u a (δ/8) ⌊u*(↑(2*T):ℝ)⌋ ω} ≤ p)
    (hb : ∀ (x y : Point), Lattice.distance x y ≤ 20*T →
      (inputs c.Λ).real {ω | K*T < c.residual P x ω - c.residual P y ω} ≤ p)
    {k : ℤ} (hk : k ∈ bins δ) :
    (inputs c.Λ).real (bad c P T a u δ K (k*(δ*T))) ≤ 3*p := by
  obtain ⟨h₁,h₂⟩ := bin_room hk hd hδ T
  unfold bad
  apply (measureReal_union_le _ _).trans
  apply (add_le_add ((measureReal_union_le _ _).trans
    (add_le_add (reach_error ht hu hu' hδ hL h₁ hr) (reach_error ht hu hu' hδ hL h₂ hr)))
    (hb _ _ (join_distance (by omega) hu hu' h₂ h₁))).trans_eq
  ring

theorem rapid_subset {v h : ℝ} (ht : 32000 ≤ T) (ht' : 6*h ≤ T)
    (hu : 0 ≤ u) (hm : u ≤ v) (hm' : v ≤ M) (hM : M ≤ 2)
    (hδ : 0 < δ) (hd : δ ≤ 1/16) (hg : v-u ≤ δ/4) (hL : 16 ≤ δ*T)
    (hh : 0 ≤ h) (hprice : H+4*(a+δ/8)+K < 2*h*δ-2) (c : Setup) (P : ℕ) :
    {ω | Rapid c ((T:ℝ)/2) M (δ*T) (c.β*(H*T)) ω} ≤ᵐ[inputs c.Λ]
      {ω | Failed c P T h v ω} ∪ ⋃ k ∈ bins δ, bad c P T a u δ K (k*(δ*T)) := by
  filter_upwards [positive_ae c] with ω hω he
  obtain ⟨i,j,x,y,hf,hy⟩ := Rapid.trim he hω (by linarith only [hL]) hu (hm.trans hm')
  obtain ⟨k,hk,hx,hx'⟩ := bin hf.ends.1 hu (hm.trans (hm'.trans hM)) hδ hd (by omega)
  by_cases hb : ω ∈ bad c P T a u δ K (k*(δ*T))
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k,hk,hb⟩)
  simp only [bad,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_lt] at hb
  exact Or.inl (splice_bound ht ht' hu hm (hm'.trans hM) hδ hg hh hprice hω hf hx hx' hy
    hb.1.1 hb.1.2 hb.2)

theorem rapid_bound (hs : Spacing J P)
    (hm : ∀ x ∈ attainable (U:Filter ℕ) C P, |x.1| ≤ M) (hM : M ≤ 2)
    (hδ : 0 < δ) (hd : δ ≤ 1/16) (hH : 0 < H) (hp : 0 < p) :
    ∀ᶠ T : ℕ in atTop, ∀ᶠ n in (U:Filter ℕ),
      (inputs (C n).Λ).real
        {ω | Rapid (C n) ((T:ℝ)/2) M (δ*T) ((C n).β*(H*T)) ω} ≤ p := by
  obtain ⟨v,u,a,hv,hu,hu',hg,hv',ha,hi⟩ := near_sup hs hm hδ hd
  have ha' : 0 ≤ a := Hull.nonneg ha
  let e := p/(1+(bins δ).card*3)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨K,hK,hb⟩ := residual_tail hs he
  let h := (H+4*(a+δ/8)+K+2)/δ
  have hh : 0 < h := by unfold h; positivity
  have hq : H+4*(a+δ/8)+K < 2*h*δ-2 := by
    rw [mul_assoc,show h*δ = _ from div_mul_cancel₀ (H+4*(a+δ/8)+K+2) hδ.ne']
    linarith
  have ht : Tendsto (fun T : ℕ => 2*T) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ => Nat.le_mul_of_pos_left _ (by decide)) tendsto_id
  filter_upwards [eventually_ge_atTop 32000,eventual_small 16 hδ,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (6*h)),
    ht.eventually (Realize.realize_floor hs ha hi (show 0 < δ/8 by positivity) he),
    longfast hs hv' hh.le 33 zero_lt_one he,hb] with T hT hL hh' hr hf hb'
  filter_upwards [hr,hf] with n hn hn'
  have hf' : (inputs (C n).Λ).real {ω | Failed (C n) P T h v ω} ≤ e := by
    simpa only [one_mul,Failed] using hn' 0 _ (around (C n) (by omega : 1 ≤ T))
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae
    (rapid_subset hT hh' hu hu' hv hM hδ hd hg hL hh.le hq (C n) P))).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add hf' ((measureReal_biUnion_finset_le _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ fun _ hk => bad_tail hT hu
      (hu'.trans (hv.trans hM)) hd hδ hL hn (hb' (C n)) hk))).trans_eq
  rw [nsmul_eq_mul,show e + (bins δ).card * (3*e) = e*(1+(bins δ).card*3) by ring]
  exact div_mul_cancel₀ _ (by positivity)

end
end KPZ.SelectedPaths
