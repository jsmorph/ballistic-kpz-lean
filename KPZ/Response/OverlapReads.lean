module

public import KPZ.Response.JoinReads
public import KPZ.Response.TimeSplit

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Rings

variable {x y z w : Input} {a b c d p q : ℝ} {B : Box} {r s : History}

private theorem remaining (hw : Regular w) (hx : Regular x) (he : x+z = w) : Regular z := by
  have hr := remainder_regular hw hx ((le_add_of_nonneg_right zero_le).trans_eq he)
  have ht : w - x = z := by
    rw [← he]
    funext i n j
    simp
  rwa [ht] at hr

private theorem adjoin (hw : Regular w) (hx : Regular x) (hz : Regular z)
    (he : x + z + y = w) (P : Prop) :
    ∃ u v, Regular u ∧ Regular v ∧ u+v = w ∧ x ≤ u ∧ z ≤ v ∧
      (P → y ≤ u) ∧ (¬P → y ≤ v) := by
  by_cases h : P
  · have he' : z + (x+y) = w := by rw [← he]; ac_rfl
    exact ⟨x+y,z,remaining hw hz he',hz,(add_comm _ _).trans he',
      le_add_of_nonneg_right zero_le,le_rfl,fun _ => le_add_of_nonneg_left zero_le,
      fun hn => (hn h).elim⟩
  · have he' : x + (z+y) = w := (add_assoc _ _ _).symm.trans he
    exact ⟨x,z+y,hx,remaining hw hx he',he',le_rfl,le_add_of_nonneg_right zero_le,
      fun hp => (h hp).elim,fun _ => le_add_of_nonneg_left zero_le⟩

/-- A split of the overlap, retaining the exterior portions on the
appropriate sides. -/
theorem split_overlap (hy : Regular y) (hp : p = max a c) (hq : q = min b d)
    (hpq : p ≤ q) (hr : Separate (read y p q B) r s) :
    ∃ u v, Regular u ∧ Regular v ∧ u+v = y ∧
      (read y a p B ++ r ++ read y q b B).Sublist (read u a b B) ∧
      (read y c p B ++ s ++ read y q d B).Sublist (read v c d B) := by
  obtain ⟨l,w,hl,hw,he,h₁,h₂⟩ := split_time hy p
  obtain ⟨m,t,hm,ht,hf,h₃,h₄⟩ := split_time hw q
  have h₅ : read m p q = read y p q := (h₃ _ _ le_rfl).trans (h₂ _ _ le_rfl)
  rw [← h₅] at hr
  obtain ⟨x,z,hx,hz,hg,hr',hs'⟩ := split_read hm hpq hr
  obtain ⟨x',z',hx',hz',hh,h₆,h₇,h₈,h₉⟩ := adjoin (y := t) hw hx hz
    (by rw [hg,hf]) (q < b)
  obtain ⟨u,v,hu,hv,huv,h₁₀,h₁₁,h₁₂,h₁₃⟩ := adjoin (y := l) hy hx' hz'
    (by rw [hh,add_comm,he]) (a < p)
  have hL (e : ℝ) (he : e ≤ p) (f : Input) (hf : Regular f) (he' : e < p → l ≤ f) :
      (read y e p B).Sublist (read f e p B) := by
    rcases he.eq_or_lt with rfl|h
    · rw [hy.read_empty]
      exact List.nil_sublist _
    rw [← h₁ _ _ le_rfl]
    exact hl.read_sublist hf (he' h) _ _ _
  have hR (e : ℝ) (he : q ≤ e) (f : Input) (hf : Regular f) (he' : q < e → t ≤ f) :
      (read y q e B).Sublist (read f q e B) := by
    rcases he.eq_or_lt with rfl|h
    · rw [hy.read_empty]
      exact List.nil_sublist _
    rw [← h₂ _ _ hpq,← h₄ _ _ le_rfl]
    exact ht.read_sublist hf (he' h) _ _ _
  have ha : a ≤ p := hp.symm ▸ le_max_left _ _
  have hb : q ≤ b := hq.symm ▸ min_le_left _ _
  have hc : c ≤ p := hp.symm ▸ le_max_right _ _
  have hd : q ≤ d := hq.symm ▸ min_le_right _ _
  have hr'' := hr'.trans (hx.read_sublist hu (h₆.trans h₁₀) _ _ _)
  have hs'' := hs'.trans (hz.read_sublist hv (h₇.trans h₁₁) _ _ _)
  refine ⟨u,v,hu,hv,huv,?_,?_⟩
  · have h₁₄ := ((hL a ha u hu h₁₂).append hr'').trans (hu.read_join ha hpq B)
    exact (h₁₄.append (hR b hb u hu fun h => (h₈ h).trans h₁₀)).trans
      (hu.read_join (ha.trans hpq) hb B)
  · have h₁₄ := ((hL c hc v hv fun h => h₁₃ (by grind)).append hs'').trans
      (hv.read_join hc hpq B)
    exact (h₁₄.append (hR d hd v hv fun h => (h₉ (by grind)).trans h₁₁)).trans
      (hv.read_join (hc.trans hpq) hd B)

end Rings

end Coordinates

end Response

end
end KPZ
