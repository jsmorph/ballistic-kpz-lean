module

public import KPZ.Trace.Speeds
public import KPZ.Trace.Savings

@[expose] public section

namespace KPZ.Trace

open MeasureTheory Filter Set Penalty Road Junction Hull Panels
open scoped NNReal Classical
noncomputable section

variable {f : Filter ℕ} {C : ℕ → Setup} {X : ℕ → Inputs → ℤ → ℤ}
  {Z : ℕ → Point → Inputs → ℝ} {W : ℕ → ℝ} {D d T N K P : ℕ} {b M ε η U : ℝ}

theorem NoSlow.cover (h : NoSlow f C P X Z W) (hw : Confined f C X W)
    (hb : PathBounds f C X d D)
    (he : ∀ M : ℝ, 0 ≤ M → (∀ x ∈ attainable f C P, |x.1| ≤ M) → PanelExcess f C X M) :
    Covered f (fun n => inputs (C n).Λ) Z (traced C X d) W := by
  intro K hK F hF U hU η hη
  by_cases hD : ∃ x ∈ attainable f C P, (D:ℝ)+2 < |x.1|
  · obtain ⟨δ,hδ,A,hA⟩ := h.no_frequent hb hD hK hU
    refine ⟨0,0,δ,A,le_rfl,hδ,?_⟩
    filter_upwards [hA] with n hn r hr hr' hw hf
    exact (hn _ hr hr' hw hf).elim
  push Not at hD
  obtain ⟨M,hM,hv,hs⟩ := speed_cap hD
  have hx := slack_pos hF
  obtain ⟨δ,hδ,A,hA⟩ := h.near_cap hs hK hU hx (half_pos hη)
  obtain ⟨m,hm,hb'⟩ := ((eventually_gt_atTop 0).and (he M hM hv _ hx)).exists
  refine ⟨⟨M,hM⟩,width M m d,δ,max m A,width_nonneg hM _ _,hδ,?_⟩
  filter_upwards [hA,hb' _ (half_pos hη),hw.start hx] with n hn he' h₀ r hr hr' hW hf
  have hmr := (le_max_left m A).trans hr'
  have hmt : m ≤ K*r := hmr.trans (Nat.le_mul_of_pos_left r hK)
  filter_upwards [hn r hr ((le_max_right _ _).trans hr') hW hf,he',h₀] with N hmv hex hstart
  refine ⟨N/(K*r)+1,shearing (K*r) M,family_size N hK hr,shear_lipschitz _ hM,?_⟩
  exact cover_event (C n) (X n) N d hM hF hm hmt hstart hmv hex

theorem NoSlow.small_tail {J : ℕ}
    (h : NoSlow f C P X (fun n => (C n).saving P T) W)
    (hs : Spacing J P) (ht : 0 < T) (hw : Confined f C X W)
    (hb : PathBounds f C X d D)
    (he : ∀ M : ℝ, 0 ≤ M → (∀ x ∈ attainable f C P, |x.1| ≤ M) → PanelExcess f C X M) :
    SmallTail f (fun n => inputs (C n).Λ) (fun n => (C n).saving P T) (traced C X d) := by
  obtain ⟨_,hg⟩ := hw.in_tube hb
  apply savings_small hs ht _ hg (h.cover hw hb he)
  obtain ⟨_,_,h'⟩ := hw
  exact h'.mono fun _ hh => zero_lt_one.trans_le hh.1

end
end KPZ.Trace
