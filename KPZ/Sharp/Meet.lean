module

public import KPZ.Sharp.Rows

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

variable {g : Grid} {c : Setup} {ω : Inputs} {i j k r t u : ℤ}
  {a b v : Vertex} {X : ℤ → ℤ}

theorem along_order (c : Setup) (X Y : ℤ → ℤ) (t : ℤ) :
    along c (pointAt X t) ≤ along c (pointAt Y t) ↔ X t ≤ Y t := by
  rw [along,along,pointAt,pointAt,time_site,time_site,space_site,space_site,
    div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),add_le_add_iff_left,
    div_le_div_iff_of_pos_right c.scale.drift_real,Int.cast_le]

theorem meet_wall (hg : FrameAt g c) (ω : Inputs) (hx : steps X) (ht : t ≤ u)
    (hl : along c (pointAt X t)+g.s/1000 ≤ i)
    (hr : (i:ℝ)+g.s/1000 ≤ along c (pointAt X u)) :
    ∃ v, Through X v ∧ OnWall c i ω v ∧ 2*t ≤ v.height ∧ v.height ≤ 2*u := by
  let Y := (wall c i).site ω
  have h (t : ℤ) := abs_le.mp
    (OnWall.along_bound (show OnWall c i ω (pointAt Y t) from rfl) hg)
  exact meet_through c ω hx ((wall c i).steps ω) ht
    ((along_order c X Y t).mp (by linarith only [hl,h t]))
    ((along_order c Y X u).mp (by linarith only [hr,h u]))

theorem before_after (a : Vertex) :
    2*before a ≤ a.height ∧ a.height ≤ 2*after a ∧
      2*after a ≤ a.height+1 ∧ a.height ≤ 2*before a+1 := by
  cases a <;> simp only [before,after,Vertex.height] <;> omega

theorem time_half_step (c : Setup) {a b : Vertex} (ht : a.height ≤ b.height+1) :
    time c a ≤ time c b+1/2 := by
  have hh : (a.height:ℝ) ≤ b.height+1 := by exact_mod_cast ht
  have hl : (1:ℝ) ≤ c.f.layers := by exact_mod_cast c.layers
  rw [time,time]
  have := c.layers
  field_simp
  linarith only [hh,hl]

def Coherent (g : Grid) (c : Setup) (X : ℤ → ℤ) (k : ℤ) (a b : Vertex) :=
  ∀ v, Through X v → a.height ≤ v.height → v.height ≤ b.height → band g c k v

theorem level_gap (g : Grid) (k : ℤ) (h : i < j) :
    levelTime g i k + (1-g.s) ≤ levelTime g j k := by
  rw [levelTime,levelTime]
  have he : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  linarith only [mul_le_mul_of_nonneg_left he g.remaining.le]

theorem meet_between (hg : FrameAt g c) (hx : steps X)
    (hi : i < r) (hj : r < j) (hu : Through X a) (hv : Through X b)
    (ha : OnWall c i ω a) (hb : OnWall c j ω b) (ht : a.height ≤ b.height)
    (h : Coherent g c X k a b) :
    ∃ v, Through X v ∧ OnWall c r ω v ∧ a.height ≤ v.height ∧ v.height ≤ b.height := by
  have he := abs_le.mp (ha.time_bound hg (h _ hu le_rfl ht))
  have hf := abs_le.mp (hb.time_bound hg (h _ hv ht le_rfl))
  have hl := level_gap g k hi
  have hr := level_gap g k hj
  have hn : a.height < b.height := lt_of_not_ge fun h' => by
    linarith only [he,hf,hl,hr,g.s_le,time_mono c h']
  obtain ⟨_,h₁,h₂,_⟩ := before_after a
  obtain ⟨h₃,_,_,h₄⟩ := before_after b
  have hm : after a ≤ before b := by omega
  have hu' := abs_le.mp (h (pointAt X (after a)) rfl h₁ (by rw [height_point]; omega))
  have hv' := abs_le.mp (h (pointAt X (before b)) rfl (by rw [height_point]; omega) h₃)
  have h₅ := time_half_step c (a := pointAt X (after a)) (b := a) h₂
  have h₆ := time_half_step c (a := b) (b := pointAt X (before b)) h₄
  have h₇ : along c (pointAt X (after a))+g.s/1000 ≤ r := by
    apply le_of_mul_le_mul_left _ g.remaining
    rw [mul_add,along_eq]
    unfold levelTime at hl he
    linarith only [h₅,hu',he,hl,g.s_le,sq_nonneg g.s]
  have h₈ : (r:ℝ)+g.s/1000 ≤ along c (pointAt X (before b)) := by
    apply le_of_mul_le_mul_left _ g.remaining
    rw [mul_add,along_eq]
    unfold levelTime at hr hf
    linarith only [h₆,hv',hf,hr,g.s_le,sq_nonneg g.s]
  obtain ⟨v,hv,hv',ha,hb⟩ := meet_wall hg ω hx hm h₇ h₈
  exact ⟨v,hv,hv',h₁.trans ha,hb.trans h₃⟩

end
end KPZ.Sharp
