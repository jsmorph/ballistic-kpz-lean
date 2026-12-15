module

public import KPZ.SelectedPaths.Arms.Tours

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}
  {d e : Wall g} {p : List Vertex}
  {a b : End g}
  {H L h₀ : ℕ} {x : Point}

open Panels

variable {r u' : ℤ} {X : ℤ → ℤ} {z : Phases g}

theorem meet_end (e : End g) (hg : FrameAt g c) (ω : Inputs) (hx : steps X) (ht : t ≤ u')
    (hl : along c (pointAt X t)+g.s/1000 ≤ i)
    (hr : (i:ℝ)+g.s/1000 ≤ along c (pointAt X u')) :
    ∃ v, Through X v ∧ e.Hit c i k ω v ∧ 2*t ≤ v.height ∧ v.height ≤ 2*u' := by
  let Y := (e.wall.road c i k).site (e.supply ω)
  have h₀ (t : ℤ) := abs_le.mp
    (Wall.Hit.along (show e.wall.Hit c i k (e.supply ω) (pointAt Y t) from rfl) hg)
  exact meet_through c ω hx ((e.wall.road c i k).steps (e.supply ω)) ht
    ((along_order c X Y t).mp (by linarith only [hl,h₀ t]))
    ((along_order c Y X u').mp (by linarith only [hr,h₀ u']))

variable {a' b' : Vertex}

theorem meet_between_ends (e : End g) (hg : FrameAt g c) (hx : steps X)
    (hi : i < r) (hj : r < j) (hu : Through X a') (hv : Through X b')
    (ha : a.Hit c i k ω a') (hb : b.Hit c j k ω b') (ht : a'.height ≤ b'.height)
    (hs : Coherent g c X k a' b') :
    ∃ v, Through X v ∧ e.Hit c r k ω v ∧ a'.height ≤ v.height ∧ v.height ≤ b'.height := by
  have he := abs_le.mp (Wall.Hit.time ha hg (hs _ hu le_rfl ht))
  have hf := abs_le.mp (Wall.Hit.time hb hg (hs _ hv ht le_rfl))
  have hl := level_gap g k hi
  have hr := level_gap g k hj
  have hn : a'.height < b'.height := lt_of_not_ge fun h' => by
    linarith only [he,hf,hl,hr,g.s_le,time_mono c h']
  obtain ⟨_,h₁,h₂,_⟩ := before_after a'
  obtain ⟨h₃,_,_,h₄⟩ := before_after b'
  have hm : after a' ≤ before b' := by omega
  have hu' := abs_le.mp (hs (pointAt X (after a')) rfl h₁ (by rw [height_point]; omega))
  have hv' := abs_le.mp (hs (pointAt X (before b')) rfl (by rw [height_point]; omega) h₃)
  have h₅ := time_half_step c (a := pointAt X (after a')) (b := a') h₂
  have h₆ := time_half_step c (a := b') (b := pointAt X (before b')) h₄
  have h₇ : along c (pointAt X (after a'))+g.s/1000 ≤ r := by
    apply le_of_mul_le_mul_left _ g.remaining
    rw [mul_add,along_eq]
    unfold levelTime at hl he
    linarith only [h₅,hu',he,hl,g.s_le,sq_nonneg g.s]
  have h₈ : (r:ℝ)+g.s/1000 ≤ along c (pointAt X (before b')) := by
    apply le_of_mul_le_mul_left _ g.remaining
    rw [mul_add,along_eq]
    unfold levelTime at hr hf
    linarith only [h₆,hv',hf,hr,g.s_le,sq_nonneg g.s]
  obtain ⟨v,hv,hv',ha,hb⟩ := meet_end e hg ω hx hm h₇ h₈
  exact ⟨v,hv,hv',h₁.trans ha,hb.trans h₃⟩

def invoice (c : Setup) (J h₀ : ℕ) (z : Phases g) (i j k : ℤ) (A B : ℝ) (ω : Inputs) :=
  ∑ r ∈ Finset.Ico i j, step c J h₀ z r k A B ω

theorem invoice_split (c : Setup) (J h₀ : ℕ) (z : Phases g) (k : ℤ) (A B : ℝ) (ω : Inputs)
    (hi : i ≤ j) (h' : j ≤ r) :
    invoice c J h₀ z i r k A B ω = invoice c J h₀ z i j k A B ω + invoice c J h₀ z j r k A B ω := by
  unfold invoice
  rw [← Finset.Ico_union_Ico_eq_Ico hi h',
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]

theorem step_le (c : Setup) (J h₀ : ℕ) (z : Phases g) (i k : ℤ) (A B : ℝ) (ω : Inputs) :
    step c J h₀ z i k A B ω ≤ A :=
  toll_le _ _ _ _ _ _ _ _

theorem invoice_bound (c : Setup) (J h₀ : ℕ) (z : Phases g) (k : ℤ) (A B : ℝ) (ω : Inputs)
    (hi : i ≤ j) :
    invoice c J h₀ z i j k A B ω ≤ ((j:ℝ)-i)*A := by
  apply (Finset.sum_le_sum (fun r _ => step_le c J h₀ z r k A B ω)).trans
  rw [Finset.sum_const,nsmul_eq_mul,Int.card_Ico,← Int.cast_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr hi),Int.cast_sub]

theorem invoice_unit (c : Setup) (J h₀ : ℕ) (z : Phases g) (i k : ℤ) (A B : ℝ) (ω : Inputs) :
    invoice c J h₀ z i (i+1) k A B ω = step c J h₀ z i k A B ω := by
  have he : Finset.Ico i (i+1) = {i} := by
    ext j
    rw [Finset.mem_Ico,Finset.mem_singleton]
    omega
  rw [invoice,he,Finset.sum_singleton]

theorem use_step (hx : steps X) (hu : Through X a') (hv : Through X b')
    (ha : a.Hit c i k ω a') (hb : b.Hit c (i+1) k ω b')
    (hz : 0 ≤ a'.height) (ht : a'.height ≤ b'.height) (hs : Coherent g c X k a' b') (A B : ℝ) :
    toll c i k a b A B ω ≤ debit c X ω (b.tag c (i+1) k b' ω) -
      debit c X ω (a.tag c i k a' ω) ∨ toll c i k a b A B ω ≤ -B := by
  obtain ⟨w,hw,hw'⟩ := debit_follows hx c ω
    (a := a.tag c i k a' ω) (b := b.tag c (i+1) k b' ω) hu hv hz ht
  have hl : Link c i k a.wall b.wall (a.supply ω) (b.supply ω) a' b'
      (debit c X ω (b.tag c (i+1) k b' ω) -
      debit c X ω (a.tag c i k a' ω)) w := by
    refine ⟨ha,hb,?_,?_⟩
    · rw [Setup.Follows,End.bits]
      exact hw
    exact fun v hv => hs v (hw' _ hv) (hw.between hv).1 (hw.between hv).2
  exact (le_max_iff.mp (hl.le A B)).symm

theorem invoice_or_loss (hg : FrameAt g c) (hx : steps X) (hu : Through X a')
    (ha : (panelWall J h₀ z i k).Hit c i k ω a')
    (hz : 0 ≤ a'.height) (hA : 0 ≤ A) (B : ℝ) (hi : i < j)
    (hv : Through X b') (hb : (panelWall J h₀ z j k).Hit c j k ω b') (ht : a'.height ≤ b'.height)
    (hs : Coherent g c X k a' b') :
    invoice c J h₀ z i j k A B ω ≤ debit c X ω ((panelWall J h₀ z j k).tag c j k b' ω) -
      debit c X ω ((panelWall J h₀ z i k).tag c i k a' ω) ∨
    invoice c J h₀ z i j k A B ω + B ≤ ((j:ℝ)-i)*A := by
  induction j using Int.inductionOn' (b := i+1) generalizing b' with
  | zero =>
    rw [invoice_unit,Int.cast_add,Int.cast_one]
    exact (use_step hx hu hv ha hb hz ht hs A B).imp_right (fun h' => by linarith! only [h',hA])
  | pred j hj _ => omega
  | succ j hj ih =>
    have h' : i < j := by omega
    obtain ⟨v,hw,hw',hl,hr⟩ := meet_between_ends (panelWall J h₀ z j k) hg hx
      h' (by omega : j < j+1) hu hv ha hb ht hs
    have hf := ih h' hw hw' hl (fun x hx h₁ h₂ => hs x hx h₁ (h₂.trans hr))
    have he := use_step hx hw hv hw' hb (hz.trans hl) hr
      (show Coherent g c X k v b' from fun x hx h₁ h₂ => hs x hx (hl.trans h₁) h₂) A B
    rw [invoice_split _ _ _ _ _ _ _ _ h'.le (by omega : j ≤ j+1),
      invoice_unit,Int.cast_add,Int.cast_one]
    rcases he with he|he
    · rcases hf with hf|hf
      · left; linarith! only [hf,he]
      right
      linarith only [hf,step_le c J h₀ z j k A B ω]
    right
    linarith! only [he,hA,invoice_bound c J h₀ z k A B ω h'.le]

end
end KPZ.SelectedPaths.Arms
