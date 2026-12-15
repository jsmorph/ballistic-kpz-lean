module

public import KPZ.Response.AnnulusObservation

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Annulus

open Calibration Fields Comparison.Endpoint Comparison.Shape Comparison.Motion

open Marks

def split (N : ℝ≥0) (a : ℝ) (y : Input) : Slices :=
  (read y 0 a,read y a N)

variable {S : Set ℝ} {y : Input} {e : Experiment} {J : Prizes} {N : ℝ≥0}
    {a b L gap : ℝ} {i j x z : ℤ} {w u : List Move} {ω : Slice} {B : Box} {R : ℕ}

@[fun_prop] theorem split_measurable (N : ℝ≥0) (a : ℝ) : Measurable (split N a) :=
  by unfold split; fun_prop

theorem split_law (N : ℝ≥0) (ha : a ∈ Set.Ioc (0:ℝ) N) :
    MeasurePreserving (split N a) law (cutsLaw N a) := by
  have hu : Uses {a,(N:ℝ)} (fun ξ => ξ (a,N)) := fun _ _ h => h _ (by simp) _ (by simp)
  have hj := future_joint ha.1 (measurable_pi_apply _) hu (by
    intro b hb
    simp at hb
    rcases hb with rfl|rfl
    · exact le_rfl
    exact ha.2)
  rw [(clock_law _ _).map_eq] at hj
  simp only [duration,sub_zero] at hj
  exact hj.comp timeline_law

theorem Sampled.join (h : Sampled S y) (h₀ : 0 ∈ S) (ha : a ∈ S) (hN : (N:ℝ) ∈ S)
    (hs : 0 ≤ a) (ht : a ≤ N) : KPZ.join (split N a y) = read y 0 N :=
  (funext (h.mesh.append h₀ ha hN hs ht)).symm

theorem path_offer (hi : i ∈ J.indices) (hd : FiniteDepth ω (J.site i))
    (hw : Path (ω B) (J.site i) w) (he : endpoint (J.site i) w = x) :
    ↑((score w:ℝ)+J.reward i) ≤ J.arrive x ω := by
  obtain ⟨k,hk,hk'⟩ := score_above ((Reversal.score_threshold hd).mpr ⟨B,w,hw,he,le_rfl⟩)
  exact le_trans (WithBot.coe_le_coe.mpr (add_le_add (Nat.cast_le.mpr hk') le_rfl))
    (Prizes.le_arrive hi hk)

theorem seam_apart (hs : e.Seam x b ω) (hd : ∀ z, FiniteDepth ω z)
    (hi : i ∈ e.A.indices) (hj : j ∈ e.B.indices)
    (hi' : endpoint (e.A.site i) w = x) (hj' : endpoint (e.B.site j) u = x+1)
    (hA : e.A.arrive x ω = ↑((score w:ℝ)+e.A.reward i))
    (hB : e.B.arrive (x+1) ω = ↑((score u:ℝ)+e.B.reward j)) :
    Coarse.Apart ω (e.A.site i) w (e.B.site j) u := by
  refine Eventually.of_forall ?_
  rintro B ⟨p,q,l,s,f,g,z,hq,rfl,rfl,hl,hf,he,he',hu,hv⟩
  have h₁ : Path (ω B) (e.A.site i) (l++g) := by
    rw [hq]
    exact hl.append (by rwa [he])
  have h₂ : Path (ω B) (e.B.site j) (f++s) := by
    rw [hq]
    exact hf.append (by rwa [he'])
  rw [endpoint_append,he] at hi'
  rw [endpoint_append,he'] at hj'
  have h₃ := path_offer (x := x+1) hi (hd _) h₁ (by rwa [endpoint_append,he])
  have h₄ := path_offer (x := x) hj (hd _) h₂ (by rwa [endpoint_append,he'])
  have h₅ := lt_of_le_of_lt h₃ hs.2
  have h₆ := lt_of_le_of_lt (add_le_add_left h₄ (↑b : WithBot ℝ)) hs.1
  simp only [Experiment.offer,hA,hB,← WithBot.coe_add,WithBot.coe_lt_coe,
    score_append,Nat.cast_add] at h₅ h₆
  linarith only [h₅,h₆]

theorem Sampled.chosen (h : Sampled S y) (h₀ : 0 ∈ S) (ha : a ∈ S) (hN : (N:ℝ) ∈ S)
    (hs : 0 ≤ a) (ht : a ≤ N) (hr : J.arrive x (read y 0 a) ≠ ⊥)
    (hd : J.free (KPZ.join (split N a y)) - J.prefixScore x (split N a y) -
      flatLevel x (read y a N) ≤ L) :
    ∃ i w v, i ∈ J.indices ∧ Segment (read y 0 a) (J.site i) w ∧ endpoint (J.site i) w = x ∧
      J.arrive x (read y 0 a) = ↑((score w:ℝ)+J.reward i) ∧
      (objective J N).Near y L i (w++v) := by
  have hx := Prizes.arrive_coe (p := split N a y) hr
  obtain ⟨i,hi,k,hk,hk'⟩ := Prizes.arrive_attained hx
  obtain ⟨w,hw,he,hw'⟩ := Segment.attained (h.reg.consistent _ _) (h.depth _ h₀ _ ha _) hk
  obtain ⟨z,hz⟩ := freeEnd_exists (h.depth _ ha _ hN x)
  obtain ⟨v,hv,_,hv'⟩ := Segment.attained (h.reg.consistent _ _) (h.depth _ ha _ hN _) hz
  refine ⟨i,w,v,hi,hw,he,by rw [hw',hk']; exact hx,
    ⟨hi,h.concat (x := J.site i) h₀ ha hN hs ht hw (by rwa [he]),Set.mem_univ _⟩,?_⟩
  rw [h.join h₀ ha hN hs ht,← hk',flatLevel] at hd
  simp only [objective,Coarse.Problem.total,score_append,Band.earned,hw',hv',Nat.cast_add]
  linarith only [hd]

theorem Sampled.observe (h : Sampled S y) (h₀ : 0 ∈ S) (ha : a ∈ S) (hN : (N:ℝ) ∈ S)
    (hs : 0 ≤ a) (ht : a ≤ N) (he : e.Admissible R gap)
    (hn : e.Near x (split N a y) L) :
    Observed e.A e.B N R a x L y := by
  obtain ⟨⟨b,hb⟩,h₁,h₂⟩ := hn
  obtain ⟨i,w,f,hi,hw,hw',hw'',hA⟩ := h.chosen h₀ ha hN hs ht hb.left h₁
  obtain ⟨j,u,v,hj,hu,hu',hu'',hB⟩ := h.chosen h₀ ha hN hs ht hb.right h₂
  have hj' : e.B.site j = e.right := by simpa [Experiment.B] using hj
  exact ⟨i,j,w,f,u,v,(he.2 i hi).1,hj'.symm ▸ he.1,hA,hB,hw,hu,by simp [hw'],by simp [hu'],
    seam_apart hb (h.depth 0 h₀ a ha) hi hj hw' hu' hw'' hu''⟩

end Annulus

end Coordinates

end Response

end
end KPZ
