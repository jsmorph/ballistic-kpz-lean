module

public import KPZ.Avoidance.Decay
public import KPZ.HeightMoments.Words

@[expose] public section

namespace KPZ.Avoidance

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Comparison.Shape Intervals Comparison.Endpoint Comparison.Motion Fields HeightMoments

variable {t : ℝ≥0} {a d e f : ℝ} {x y i j k : ℤ} {ρ : Timeline} {D : Box} {w : List Move}

structure Histories (t : ℝ≥0) (ρ : Timeline) : Prop where
  order : Ordered t ρ
  empty_cut : ∀ a ∈ cuts t, ρ (a,a) = empty
  finite : ∀ a ∈ cuts t, ∀ d ∈ cuts t, ∀ i, FiniteDepth (ρ (a,d)) i

theorem histories (t : ℝ≥0) : ∀ᵐ ρ ∂process, Histories t ρ := by
  have he : ∀ᵐ ρ ∂process, ∀ a ∈ cuts t, ρ (a,a) = empty :=
    (ae_ball_iff (cuts_countable t)).mpr fun _ _ => inactive le_rfl
  have hf : ∀ᵐ ρ ∂process, ∀ a ∈ cuts t, ∀ d ∈ cuts t, ∀ i, FiniteDepth (ρ (a,d)) i :=
    (ae_ball_iff (cuts_countable t)).mpr fun a _ =>
      (ae_ball_iff (cuts_countable t)).mpr fun d _ =>
        (clock_law a d).quasiMeasurePreserving.ae (finite_depth _)
  filter_upwards [ordered t,he,hf] with ρ ho he hf using ⟨ho,he,hf⟩

theorem Histories.price (h : Histories t ρ) (ha : a ∈ cuts t) (hd : d ∈ cuts t)
    (had : a ≤ d) (hp : Path (ρ (a,d) D) x w) (hy : endpoint x w = y) :
    Route a d x y ρ ∧ passage a d x y ρ ≤ speed*(d-a) - score w := by
  obtain ⟨n,hn,hk⟩ := score_above ((Reversal.score_threshold (h.finite a ha d hd x)).mpr
    (show ∃ B, Leg (ρ (a,d) B) x y (score w) from ⟨D,w,hp,hy,le_rfl⟩))
  refine ⟨⟨had,by simp [reaches,scoreAt,hn],?_⟩,?_⟩
  · rintro rfl
    rw [h.empty_cut a ha] at hn
    obtain ⟨B,u,hu,he,hs⟩ := score_has_path hn
    change Path [] x u at hu
    cases hu
    exact ⟨he,by rw [passage,Q0,h.empty_cut a ha,score0_eq hn,span le_rfl,← hs];simp [score]⟩
  rw [passage,Q0,score0_eq hn,span had]
  exact sub_le_sub_left (Nat.cast_le.mpr hk) _

def Prefix (ρ : Timeline) (D : Box) (w : List Move) (e : ℝ) (j : ℤ) :=
  ∃ u v, w = u ++ v ∧ Path (ρ (0,e) D) 0 u ∧ endpoint 0 u = j

theorem Histories.portion (h : Histories t ρ) (he : e ∈ cuts t) (hf : f ∈ cuts t)
    (hef : e < f) (hp : Path (ρ (0,t) D) 0 w) (hi : endpoint 0 w = i)
    (hw : passageScore 0 i (ρ (0,t)) = ↑(score w))
    (hj : Prefix ρ D w e j) (hk : Prefix ρ D w f k) :
    Portion (cuts t) 0 t e f 0 i j k 0 ρ := by
  have h₀ := (cuts_sub t he).1
  have h₁ := (cuts_sub t hf).2
  rw [h.order.append hf (cut_end _) h₁] at hp
  obtain ⟨u,v,heq,hu,hv⟩ := hp.split
  obtain ⟨u',v',heq',hu',hv'⟩ := hk
  obtain rfl := prefix_unique hu hu' (heq.symm.trans heq')
  rw [heq,endpoint_append,hv'] at hi
  rw [hv'] at hv
  rw [h.order.append he hf hef.le] at hu
  obtain ⟨r,s,heq₂,hr,hs⟩ := hu.split
  obtain ⟨r',s',heq₃,hr',hs'⟩ := hj
  rw [heq₂,List.append_assoc] at heq
  obtain rfl := prefix_unique hr hr' (heq.symm.trans heq₃)
  rw [heq₂,endpoint_append,hs'] at hv'
  rw [hs'] at hs
  obtain ⟨h₂,h₃⟩ := h.price (cut_zero _) he h₀ hr hs'
  obtain ⟨h₄,h₅⟩ := h.price he hf hef.le hs hv'
  obtain ⟨h₆,h₇⟩ := h.price hf (cut_end _) h₁ hv hi
  refine ⟨he,hf,hef,h₂,h₄.path,h₆,?_⟩
  conv_rhs =>
    rw [passage,Q0,score0_eq hw,span t.coe_nonneg,heq,score_append,score_append,
      Nat.cast_add,Nat.cast_add]
  linarith only [h₃,h₅,h₇]

end
end KPZ.Avoidance
