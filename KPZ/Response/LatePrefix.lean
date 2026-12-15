module

public import KPZ.Response.LateEntry

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Late

open Exposure Meeting

open Coordinates Annulus Band

variable {S : Set ℝ} {y : Input} {n N : ℝ≥0} {R : ℕ} {H E L A a g : ℝ}
    {J : Prizes} {i x : ℤ} {w v : List Move} {e : Experiment}

theorem Entry.through (h : Entry S n N R H E y)
    (h₃ : (N:ℝ)/3 ∈ S) (hp : (pivot N:ℝ) ∈ S) (h₂ : (N:ℝ)/2 ∈ S) (ha : a ∈ S)
    (hn : (n:ℝ) ≤ N/3) (ht : (N:ℝ)/2 ≤ a)
    (hl : L ≤ beta n) (hA : 4*E+L ≤ A) (hi : i ∈ J.indices) (hi' : J.site i ∈ window 0 R)
    (hw : Segment (read y 0 a) (J.site i) w) (he : endpoint (J.site i) w = x)
    (hs : J.arrive x (read y 0 a) = ↑((score w:ℝ)+J.reward i))
    (hW : (objective J N).Near y L i (w++v)) :
    ∀ᶠ B in atTop, Through N A (timeline y) B a J x := by
  have hn₀ := N.coe_nonneg
  have hn₁ : (N:ℝ)/3 ≤ pivot N := by rw [pivot]; push_cast; linarith
  have hn₂ : (pivot N:ℝ) ≤ N/2 := by rw [pivot]; push_cast; linarith
  obtain ⟨p,w,rfl,hp₀,hw⟩ := h.split h.start ha h.cut n.coe_nonneg (by linarith) hw
  rw [List.append_assoc] at hW
  obtain ⟨q,hq,hq',hq₁,hq₂⟩ := h.replace hi' hW hl hp₀ hA
  obtain ⟨f,w,rfl,hf,hw⟩ := h.split h.cut ha h₃ hn (by linarith) hw
  obtain ⟨u,w,rfl,hu,hw⟩ := h.split h₃ ha hp hn₁ (hn₂.trans ht) hw
  obtain ⟨l,w,rfl,hl',hw⟩ := h.split hp ha h₂ hn₂ ht hw
  have hP := h.concat h.start h.cut h₃ n.coe_nonneg hn hp₀ hf
  have hQ := h.concat h.start h.cut h₃ n.coe_nonneg hn hq (g := f) (by rwa [hq'])
  have he' : endpoint 0 (q++f) = endpoint (J.site i) (p++f) := by
    rw [endpoint_append,endpoint_append,hq']
  rw [← endpoint_append (J.site i) p f] at hu hl' hw
  simp only [List.append_assoc] at hq₁ hq₂
  simp only [endpoint_append] at he
  filter_upwards [hP,hQ,hu,hl',hw,hq₁] with B hP hQ hu hl' hw hq₁
  refine ⟨i,p++f,_,w,score u+score l,hi,hP,hw,?_,⟨q++f,u,l,w++v,?_,?_,hQ,he',hu,hl',rfl,rfl⟩,?_⟩
  · rwa [endpoint_append]
  · simpa only [List.append_assoc,timeline] using hq₁
  · simpa only [List.append_assoc] using hq₂
  · change J.arrive x (read y 0 a) ≤ _
    rw [hs,WithBot.coe_le_coe]
    simp only [score_append,Nat.cast_add]
    exact le_of_eq (by ring)

theorem Entry.no_late (h : Entry S n N R H E y)
    (h₃ : (N:ℝ)/3 ∈ S) (hp : (pivot N:ℝ) ∈ S) (h₂ : (N:ℝ)/2 ∈ S) (ha : a ∈ S)
    (hn : (n:ℝ) ≤ N/3) (ht : (N:ℝ)/2 ≤ a) (ht' : a ≤ N)
    (hl : L ≤ beta n) (hA : 4*E+L ≤ A)
    (hb : Both N A (timeline y)) (he : e.Admissible R g) :
    ¬e.Near x (split N a y) L := by
  rintro ⟨⟨b,hs⟩,h₁,h₂'⟩
  have ha₀ : 0 ≤ a := le_trans (by positivity) ht
  obtain ⟨i,w,f,hi,hw,hw',hw'',hA'⟩ := h.chosen h.start ha h.finish ha₀ ht' hs.left h₁
  obtain ⟨j,u,v,hj,hu,hu',hu'',hB'⟩ := h.chosen h.start ha h.finish ha₀ ht' hs.right h₂'
  have hj' : e.B.site j = e.right := by simpa [Experiment.B] using hj
  exact impossible h.toSampled h.start h₃ hp h₂ ha h.finish ht hs hb
    (h.through h₃ hp h₂ ha hn ht hl hA hi (he.2 i hi).1 hw hw' hw'' hA')
    (h.through h₃ hp h₂ ha hn ht hl hA hj (hj'.symm ▸ he.1) hu hu' hu'' hB')

end Late

end Response

end
end KPZ
