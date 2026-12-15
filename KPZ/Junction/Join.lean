module

public import KPZ.Junction.Tiles

@[expose] public section

namespace KPZ.Junction

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local

structure Spacing (J P : ℕ) : Prop where
  large : 400000 ≤ J
  wide : 12*J ≤ P

theorem Spacing.big {J P : ℕ} (h : Spacing J P) : 15503 < P := by
  have := h.large
  have := h.wide
  omega

def joinBound (P : ℕ) : ℝ := P+4

theorem joinBound_pos (P : ℕ) : 0 < joinBound P := by unfold joinBound; positivity

namespace Setup

variable {c : Setup} {s : Bool} {z y : Point} {J P : ℕ} {ω : Inputs} {u v : Vertex}
  {a b : Marked}

structure Ready (c : Setup) (P : ℕ) (z : Point) (s : Bool) (ω : Inputs) (a : Marked) : Prop where
  path : c.On s (c.selected s z P ω) ω a.point
  close : 3*|c.row a.point-z.1| ≤ (P:ℤ)
  change : |a.value-(c.cut P z s a.point ω).value| ≤ c.light P z ω / 2

theorem Ready.arm (h : c.Ready P z s ω a) (hp : 0 < P) : c.Arm P z s ω a.point :=
  ⟨h.path,by have := h.close; omega⟩

theorem node_ready (c : Setup) (h : Spacing J P) (z : Point) (s : Bool) (ω : Inputs) :
    c.Ready P z s ω (c.junction P z ω) := by
  refine ⟨c.node_on _ _ _ _,?_,c.node_change h.big _ _ _⟩
  change 3*|c.row (c.node P z ω)-z.1| ≤ _
  have := h.large
  have := h.wide
  have := c.node_row P z ω
  omega

theorem Available.ready (h : c.Available P z ω a) (hs : Spacing J P) :
    ∃ s, c.Ready P z s ω a := by
  rcases h with rfl|⟨s,hp,ht,he⟩
  · exact ⟨false,c.node_ready hs _ _ _⟩
  refine ⟨s,hp,ht,?_⟩
  rw [congrArg Marked.value he,sub_self,abs_zero]
  exact div_nonneg (c.light_nonneg _ _ _) (by norm_num)

theorem Follows.relabel {x : ℝ} {p : List Vertex} (h : c.Follows ω a b x p)
    {a' b' : Marked} (ha : a'.point = a.point) (hb : b'.point = b.point) :
    c.Follows ω a' b' (x + (a'.value-a.value) + (b.value-b'.value)) p := by
  obtain ⟨r,hr,rfl⟩ := h
  refine ⟨r,by rwa [ha,hb],?_⟩
  rw [cost,cost,ha,hb,corrected,corrected]
  ring

private theorem join_abs {x y r h k X Y : ℝ}
    (hx : |x| ≤ ((P:ℝ)+1)*X) (hy : |y| ≤ ((P:ℝ)+1)*Y) (hr : |r| ≤ X)
    (hh : |h| ≤ X/2) (hk : |k| ≤ Y/2) :
    |x+r+y+h+k| ≤ joinBound P * (X+Y) := by
  rw [abs_le,joinBound]
  rw [abs_le] at hx hy hr hh hk
  constructor <;> linarith

private theorem cut_point (c : Setup) (P : ℕ) (z : Point) (s : Bool) (w : Vertex) (ω : Inputs) :
    (c.cut P z s w ω).point = w := rfl

theorem join (ha : c.Ready P z s ω a) (hb : c.Ready P y (!s) ω b) (hp : 0 < P)
    (hx : |c.column b.point-c.column a.point|+16 ≤ c.row b.point-c.row a.point)
    (ht : 3*(c.row b.point-c.row a.point) ≤ (P:ℤ)) :
    ∃ q p, c.Follows ω a b q p ∧ |q| ≤ joinBound P * (c.light P z ω+c.light P y ω) ∧
      ∀ w ∈ a.point::p, c.Arm P z s ω w ∨ c.Arm P y (!s) ω w := by
  obtain ⟨w,hw,hv,hw₁,hw₂⟩ := c.cross ha.path hb.path hx
  have h₁ := ha.close
  have h₂ := hb.close
  simp only [abs_eq_max_neg] at h₁ h₂
  have hw' : c.Arm P z s ω w := ⟨hw,by rw [abs_lt]; omega⟩
  have hv' : c.Arm P y (!s) ω w := ⟨hv,by rw [abs_lt]; omega⟩
  obtain ⟨q,p,hq,hq',hu⟩ := c.along_arm (ha.arm hp) hw' (c.height_lt hw₁).le
  obtain ⟨r,t,hr,hr',hu'⟩ := c.along_arm hv' (hb.arm hp) (c.height_lt hw₂).le
  have e : (c.cut P z s w ω).point = (c.cut P y (!s) w ω).point :=
    (cut_point c P z s w ω).trans (cut_point c P y (!s) w ω).symm
  have hchange := c.switch_arm hw' hv
  have hjoin := ((hq.append (Follows.change c ω e)).append hr).relabel
    (a' := a) (b' := b) rfl rfl
  rw [List.append_nil] at hjoin
  refine ⟨_,_,hjoin,?_,?_⟩
  · have hx₁ : elapsed c.f a.point w ≤ (P:ℝ)+1 :=
      (c.elapsed_bound _ _).trans (by
        have h : (c.row w:ℝ) - c.row a.point ≤ P := by
          exact_mod_cast (show c.row w - c.row a.point ≤ P by omega)
        linarith)
    have hx₂ : elapsed c.f w b.point ≤ (P:ℝ)+1 :=
      (c.elapsed_bound _ _).trans (by
        have h : (c.row b.point:ℝ) - c.row w ≤ P := by
          exact_mod_cast (show c.row b.point - c.row w ≤ P by omega)
        linarith)
    exact join_abs (hq'.trans (mul_le_mul_of_nonneg_right hx₁ (c.light_nonneg _ _ _)))
      (hr'.trans (mul_le_mul_of_nonneg_right hx₂ (c.light_nonneg _ _ _))) hchange ha.change
      ((abs_sub_comm _ _).le.trans hb.change)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Or.inl (ha.arm hp)
    rcases List.mem_append.mp hx with hx|hx
    · exact Or.inl (hu _ (List.mem_cons_of_mem _ hx))
    · exact Or.inr (hu' _ (List.mem_cons_of_mem _ hx))

end Setup

end
end KPZ.Junction
