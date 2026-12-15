module

public import KPZ.ShortRows.Design

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration
open scoped Classical

namespace Recipe

def centers (D : ℝ) (K : ℕ) (w W : ℝ) : Box :=
  ((window 0 (2*⌈D⌉₊*K+2)).image (fun i => i*(⌈w⌉₊:ℤ))).filter
    (fun c => |(c:ℝ)| ≤ D*W+2*w)

variable {D δ H e u w W : ℝ} {K : ℕ} {s r : ℝ≥0} {P : Recipe D}

theorem centers_card : (centers D K w W).card ≤ 4*⌈D⌉₊*K+5 := by
  apply (Finset.card_filter_le _ _).trans
  apply Finset.card_image_le.trans
  rw [window_card]
  exact le_of_eq (by ring)

theorem centers_cover (hD : 2 ≤ D) (hw : 1 ≤ w) (hW : W ≤ 2*K*w)
    {x : ℝ} (hx : |x| ≤ D*W) :
    ∃ c ∈ centers D K w W, |(c:ℝ)-x| ≤ 2*w := by
  have hw' := zero_lt_one.trans_le hw
  let M := ⌈w⌉₊
  let i := ⌊x/(M:ℝ)⌋
  have hM : w ≤ M := Nat.le_ceil _
  have hM' : (M:ℝ) ≤ 2*w := (Nat.ceil_lt_add_one hw'.le).le.trans (by linarith)
  have hp := hw'.trans_le hM
  have hi : |(i:ℝ)*M-x| ≤ (M:ℝ) := by
    have hl : (i:ℝ)*M ≤ x := (le_div_iff₀ hp).mp (Int.floor_le _)
    have hr : x < ((i:ℝ)+1)*M := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hm : |(i:ℝ)| ≤ (2*(⌈D⌉₊:ℝ)*K+2) := by
    apply le_of_mul_le_mul_right _ hp
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
    have h₁ := mul_le_mul_of_nonneg_left hW (show 0 ≤ D by linarith)
    have h₂ := mul_le_mul_of_nonneg_left hM
      (show 0 ≤ 2*D*K from mul_nonneg (by linarith) (Nat.cast_nonneg K))
    have h₃ := mul_le_mul_of_nonneg_right (Nat.le_ceil D)
      (show 0 ≤ (K:ℝ)*M by positivity)
    linarith only [h₁,h₂,h₃,hx,hp,hi,abs_sub_abs_le_abs_sub ((i:ℝ)*M) x]
  have hk : i ∈ window 0 (2*⌈D⌉₊*K+2) := by
    rw [mem_window,sub_zero,← Nat.cast_le (α := ℝ)]
    simpa using hm
  let c := i*(M:ℤ)
  have hc : |(c:ℝ)-x| ≤ 2*w := by simpa [c] using hi.trans hM'
  exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,hk,rfl⟩,
    by linarith only [hx,hc,abs_sub_abs_le_abs_sub (c:ℝ) x]⟩,hc⟩

structure Integral (s : ℝ≥0) (u : ℝ) : Prop where
  start : ∃ m : ℤ, u = m
  step : ∃ m : ℤ, (s:ℝ) = 4*m

theorem Ready.margin (h : P.Ready δ H e K s r) :
    2*spatialWidth s + ⌈P.width*spatialWidth s⌉₊ + 1 ≤ P.reach*spatialWidth s := by
  have hh := Nat.ceil_lt_add_one
    (mul_nonneg P.wide.le (zero_le_one.trans h.wide))
  unfold reach
  linarith only [hh,h.wide,mul_le_mul_of_nonneg_right P.size (zero_le_one.trans h.wide)]

def Ready.catalogue (h : P.Ready δ H e K s r) (g : Integral s u) : (h.layout u).Catalogue where
  centers := centers D K (spatialWidth s) (spatialWidth r)
  radius := ⌈P.width*spatialWidth s⌉₊
  cover := by
    intro x hx
    obtain ⟨c,hc,hp⟩ := centers_cover P.size h.wide h.span.W hx
    exact ⟨c,hc,(add_le_add_left (add_le_add_left hp _) _).trans h.margin⟩
  fits := by
    intro c hc i hi
    have h₁ := (Finset.mem_filter.mp hc).2
    have h₂ : |(i:ℝ)-c| ≤ (⌈P.width*spatialWidth s⌉₊:ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (mem_window.mp hi)
    rw [(h.layout u).mem_box]
    change |(i:ℝ)| ≤ (D+1)*spatialWidth r
    change |(c:ℝ)| ≤ D*spatialWidth r+2*spatialWidth s at h₁
    have h₃ := (h.layout u).R_le
    change P.reach*spatialWidth s ≤ spatialWidth r at h₃
    linarith only [h₁,h₂,h₃,h.margin,abs_sub_abs_le_abs_sub (i:ℝ) c]
  front := by
    intro j
    obtain ⟨m,hm⟩ := g.start
    obtain ⟨l,hl⟩ := g.step
    have he : (h.layout u).front j = ((m+j*(4*l)+l:ℤ):ℝ) := by
      change u + j*(s:ℝ) + (s:ℝ)/4 = _
      push_cast
      rw [hm,hl]
      ring
    rw [he,Int.floor_intCast,Int.ceil_intCast]
  back := by
    intro j
    obtain ⟨m,hm⟩ := g.start
    obtain ⟨l,hl⟩ := g.step
    have he : (h.layout u).back j = ((m+j*(4*l)+3*l:ℤ):ℝ) := by
      change u + j*(s:ℝ) + 3*(s:ℝ)/4 = _
      push_cast
      rw [hm,hl]
      ring
    rw [he,Int.floor_intCast,Int.ceil_intCast]

theorem Ready.card (h : P.Ready δ H e K s r) (g : Integral s u) :
    Fintype.card (h.catalogue g).Entry ≤ count D K := by
  unfold Layout.Catalogue.Entry
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe,Fintype.card_bool,count]
  change K*((centers D K (spatialWidth s) (spatialWidth r)).card*2) ≤ _
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ centers_card)) (le_of_eq (by ring))

end Recipe

end
end KPZ.ShortRows
