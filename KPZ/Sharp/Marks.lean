module

public import KPZ.Sharp.Bill

@[expose] public section

namespace KPZ.Sharp

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction Hull Panels Lower

def Confined (g : Grid) (c : Setup) (X : ℤ → ℤ) (l r : ℕ) (k : ℤ) :=
  ∀ v, Here c X l r v → band g c k v

structure AtMark (g : Grid) (c : Setup) (X : ℤ → ℤ) (J P t : ℕ) (ω : Inputs)
    (a : Marked) (i : ℤ) : Prop where
  hit : Touch c P ω X a
  lo : 2*Panels.layer c t ≤ a.point.height
  hi : c.row a.point ≤ (t:ℤ)+2*J
  found : ∀ k, Confined g c X t (t+2*J) k → OnWall c i ω a.point ∧
    labelAt c i a.point ω = a

variable {g : Grid} {c : Setup} {ω : Inputs} {i j k : ℤ} {J P t N : ℕ}
  {a b : Marked} {X : ℤ → ℤ}

theorem candidate_wall (c : Setup) (ω : Inputs) (P t : ℕ) (U : ℝ) :
    ∃ z : Point, ∃ i : ℤ, z.1 = t ∧ c.selected true z P ω = tile i (t-i) ∧
      U+40 ≤ i ∧ (i:ℝ) ≤ U+7800 := by
  let j := ⌊U⌋+7800
  let z : Point := (t,2*j-t)
  let u := c.pick true z P ω
  refine ⟨z,j-250*u.val,rfl,?_,?_,?_⟩
  · change offset true z u = _
    ext <;> simp [Junction.offset,z,Junction.orient,mirror,tile]; omega
  · have hu : (u.val:ℝ) ≤ 31 := by exact_mod_cast (show u.val ≤ 31 by omega)
    unfold j
    push_cast
    linarith only [Int.lt_floor_add_one U,hu]
  unfold j
  push_cast
  linarith only [Int.floor_le U,Nat.cast_nonneg (α := ℝ) u.val]

theorem chosen_wall (hs : Spacing J P) (hg : FrameAt g c) (hx : steps X)
    (hh : Confined g c X t (t+2*J) k) (ω : Inputs) :
    ∃ a i, AtMark g c X J P t ω a i := by
  let U := along c (siteAt c X t)
  obtain ⟨z,i,hz,hi,hl,hr⟩ := candidate_wall c ω P t U
  have ht : t ≤ t+2*J := by omega
  have ha : along c (siteAt c X t)+g.s/1000 ≤ i := by
    linarith only [hl,g.s_le]
  have hb : (i:ℝ)+g.s/1000 ≤ along c (siteAt c X (t+2*J)) := by
    have he := abs_le.mp (hh _ (at_here _ _ le_rfl ht))
    have hf := abs_le.mp (hh _ (at_here _ _ ht le_rfl))
    have h₁ := along_eq g c (siteAt c X t)
    have h₂ := along_eq g c (siteAt c X (t+2*J))
    rw [time_at] at h₁ h₂
    push_cast at h₂
    have h₃ := mul_le_mul_of_nonneg_left hr g.remaining.le
    apply le_of_mul_le_mul_left _ g.remaining
    unfold U at h₃
    linarith only [he,hf,h₁,h₂,h₃,g.s_pos,g.s_le,sq_nonneg g.s,
      show 400000 ≤ (J:ℝ) by exact_mod_cast hs.large]
  obtain ⟨v,hv,hw,h₁,h₂⟩ := meet_wall hg ω hx ((layer_mono c).monotone ht) ha hb
  have h₃ : moment c (Panels.layer c t) ≤ c.row v := c.row_mono h₁
  have h₄ : c.row v ≤ moment c (Panels.layer c (t+2*J)) := c.row_mono h₂
  rw [moment_layer] at h₃ h₄
  push_cast at h₄
  refine ⟨labelAt c i v ω,i,⟨⟨z,.inr ⟨true,?_,?_,?_⟩⟩,hv⟩,h₁,h₄,fun _ _ => ⟨hw,rfl⟩⟩
  · change c.On true (c.selected true z P ω) ω v
    rw [hi,on_wall]; exact hw
  · change 3*|c.row v-z.1| ≤ (P:ℤ)
    rw [hz,abs_of_nonneg (sub_nonneg.mpr h₃)]
    have := hs.wide
    omega
  change labelAt c i v ω = c.cut P z true v ω
  rw [Setup.cut,Setup.mark,hi,value_at]
  rfl

theorem mark_exists (hs : Spacing J P) (hg : FrameAt g c) (hx : steps X)
    (ω : Inputs) (t : ℕ) : ∃ a i, AtMark g c X J P t ω a i := by
  by_cases h : ∃ k, Confined g c X t (t+2*J) k
  · exact chosen_wall hs hg hx h.choose_spec ω
  obtain ⟨a,ha,hl,hr,_⟩ := future hs ω hx c (Panels.layer c t)
  rw [moment_layer] at hr
  exact ⟨a,0,ha,hl,hr,fun k hk => (h ⟨k,hk⟩).elim⟩

theorem AtMark.row (h : AtMark g c X J P t ω a i) :
    (t:ℤ) ≤ c.row a.point := by
  rw [← moment_layer c]
  exact c.row_mono h.lo

theorem AtMark.time (h : AtMark g c X J P t ω a i) :
    (t:ℝ) ≤ time c a.point ∧ time c a.point ≤ (t:ℝ)+2*J+1 := by
  have he := time_bounds c a.point
  have hf : (c.row a.point:ℝ) ≤ (t:ℝ)+2*J := by exact_mod_cast h.hi
  exact ⟨(show (t:ℝ) ≤ c.row a.point by exact_mod_cast h.row).trans he.1,
    by linarith only [he,hf]⟩

theorem AtMark.active (h : AtMark g c X J P t ω a i) (ht : t+2*J < N) :
    Active c P ω X N a := by
  have he := h.hi
  have hf : c.row a.point < moment c (Panels.layer c N) := by rw [moment_layer]; omega
  exact ⟨h.hit,(by have : 0 ≤ Panels.layer c t := by unfold Panels.layer; positivity
                   exact le_trans (by omega) h.lo),
    (c.height_lt hf).le⟩

end
end KPZ.Sharp
