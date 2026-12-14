module

public import KPZ.PressureBlocks.Tilt

@[expose] public section

namespace KPZ.PressureBlocks

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Barrier Real
open scoped Witness

variable {H h n k i j : ℕ} {A B : Set Node} {S U : Set ℤ} {x y z : ℤ} {r s w : ℝ}

theorem attach_points (hn : ∀ a ∈ A, a.1 ≤ H) (hm : ∀ b ∈ B, b.1 ≤ H)
    (hp : ∀ a ∈ A, 1/2 ≤ (clocks a.1).real (offer a.1 x a.2 s))
    (hq : ∀ b ∈ B, 1/2 ≤ (clocks (H-b.1:ℕ)).real (offer (H-b.1:ℕ) b.2 y s))
    (hr : s+(r+s) ≤ w) :
    (grid 1 H).real (link A B r) ≤ 4*(clocks H).real (offer H x y w) := by
  let f : Node → Node := fun _ => (0,x)
  let g : Node → Node := fun _ => (H,y)
  have hf (a) (ha : a ∈ A) : 1/2 ≤ (grid 1 H).real (deal (f a) a s) := by
    rw [deal_prob (show (f a).1 ≤ a.1 from Nat.zero_le _) (hn _ ha)]
    simpa only [f,Nat.sub_zero] using hp _ ha
  have hg (b) (hb : b ∈ B) : 1/2 ≤ (grid 1 H).real (deal b (g b) s) := by
    rw [deal_prob (show b.1 ≤ (g b).1 from hm _ hb) (show (g b).1 ≤ H from le_rfl)]
    exact hq _ hb
  apply (attach _ f g hn hm (fun _ _ => le_rfl) hf hg).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs : f '' A ⊆ level 0 {x} := by rintro _ ⟨a,_,rfl⟩; exact ⟨rfl,rfl⟩
  have ht : g '' B ⊆ level H {y} := by rintro _ ⟨b,_,rfl⟩; exact ⟨rfl,rfl⟩
  apply (measureReal_mono (link_mono hs ht hr) (measure_ne_top _ _)).trans
  rw [level_offer (Nat.zero_le _) le_rfl,Nat.sub_zero,offers_singleton]

theorem attach_window (hh : h+n ≤ H) (D : Box)
    (hp : ∀ i : ℕ, h ≤ i → i ≤ h+n → 1/2 ≤ (clocks i).real (offer i x x s))
    (hq : ∀ j : ℕ, H-(h+n) ≤ j → j ≤ H-h → 1/2 ≤ (clocks j).real (offer j y y s))
    (hr : s+(r+s) ≤ w) :
    (law D n).real (crossing {x} {y} r) ≤ 4*(clocks H).real (offer H x y w) := by
  apply (crossing_prob hh D _ _ _).trans
  apply attach_points (A := block h n {x}) (B := block h n {y})
    (fun _ ha => ha.1.2.trans hh) (fun _ hb => hb.1.2.trans hh) _ _ hr
  · intro a ha
    rw [show a.2 = x from ha.2]
    exact hp _ ha.1.1 ha.1.2
  · intro b hb
    rw [show b.2 = y from hb.2]
    exact hq _ (Nat.sub_le_sub_left hb.1.2 _) (Nat.sub_le_sub_left hb.1.1 _)

theorem attach_level (hh : h+n+k = H)
    (hp : ∀ a ∈ S, 1/2 ≤ (clocks h).real (offer h x a s))
    (hq : ∀ b ∈ U, 1/2 ≤ (clocks k).real (offer k b y s))
    (hr : s+(r+s) ≤ w) :
    (clocks n).real (offers n S U r) ≤ 4*(clocks H).real (offer H x y w) := by
  have he := level_offer (Nat.le_add_right h n) (show h+n ≤ H by omega) S U r
  rw [Nat.add_sub_cancel_left] at he
  rw [← he]
  apply attach_points _ _ _ _ hr
  · exact fun a ha => (show a.1 = h from ha.1).le.trans (by omega)
  · exact fun b hb => (show b.1 = h+n from hb.1).le.trans (by omega)
  · intro a ha
    rw [show a.1 = h from ha.1]
    exact hp _ ha.2
  · intro b hb
    rw [show b.1 = h+n from hb.1,show H-(h+n) = k by omega]
    exact hq _ hb.2

theorem join_offers (hh : i+j = H) (hr : r+s ≤ w) :
    (clocks i).real (offer i x y r)*(clocks j).real (offer j y z s) ≤
      (clocks H).real (offer H x z w) := by
  let a : Node := (0,x)
  let b : Node := (i,y)
  let c : Node := (H,z)
  have hb : b.1 ≤ H := by dsimp [b]; omega
  have hc : c.1 ≤ H := le_rfl
  have hf : Reads (n := H) (Set.Iio i) (deal a b r) :=
    (read_deal hb _ _).mono (fun _ ht => ht.2)
  have hg : Reads (n := H) (Set.Ici i) (deal b c s) :=
    (read_deal hc _ _).mono (fun _ ht => ht.1)
  have he : (grid 1 H).real (deal a b r ∩ deal b c s) =
      (grid 1 H).real (deal a b r)*(grid 1 H).real (deal b c s) := by
    rw [measureReal_def,hf.indep hg hb,ENNReal.toReal_mul]
    rfl
  rw [deal_prob (show a.1 ≤ b.1 from Nat.zero_le _) hb,
    deal_prob (show b.1 ≤ c.1 from hb) hc] at he
  simp only [a,b,c,Nat.sub_zero,show H-i=j by omega] at he
  rw [← he]
  apply le_trans (b := (grid 1 H).real (deal a c (r+s)))
  · apply real_mono_ae
    filter_upwards [coherent_ae 1 H] with ω hω h
    exact deal_append hω hc h.1 h.2
  rw [deal_prob (show a.1 ≤ c.1 from Nat.zero_le _) hc]
  simp only [a,c,Nat.sub_zero]
  exact measureReal_mono (fun ω ⟨D,k,h,h'⟩ => ⟨D,k,h,h'.trans_le hr⟩) (measure_ne_top _ _)

end
end KPZ.PressureBlocks
