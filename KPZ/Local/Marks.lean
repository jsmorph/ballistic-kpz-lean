module

public import KPZ.Local.Potential

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

variable {f : Frame} {Λ n m R : ℕ} {a b : Point} {r : Rule f} {l t : Label f} {β u : ℝ}
  {F H : Inputs → ℝ} {φ : Inputs → Inputs}

theorem Regular.comp (h : Regular Λ F) (hp : MeasurePreserving φ (inputs Λ) (inputs Λ)) :
    Regular Λ (F ∘ φ) := ⟨h.meas.comp hp.measurable,hp.integrable_comp_of_integrable h.int⟩

theorem Regular.div (h : Regular Λ F) (u : ℝ) :
    Regular Λ (fun ω => F ω / u) := ⟨h.meas.div_const _,h.int.div_const _⟩

theorem Small.comp (h : Small Λ F β) (hp : MeasurePreserving φ (inputs Λ) (inputs Λ)) :
    Small Λ (F ∘ φ) β := by
  refine ⟨h.toRegular.comp hp,?_⟩
  have hm : Measurable (fun ω => |F ω|) := continuous_abs.measurable.comp h.meas
  exact (integral_preserving hp hm).le.trans h.bound

theorem Small.div (h : Small Λ F β) (hu : 0 < u) :
    Small Λ (fun ω => F ω / u) (β/u) := by
  refine ⟨h.toRegular.div _,?_⟩
  simp only [abs_div,abs_of_pos hu]
  rw [integral_div]
  exact div_le_div_of_nonneg_right h.bound hu.le

/-- Correction at the label's period mark at a. -/
def G (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (ω : Inputs) :=
  (rawMark Λ r l a ω + rawMark Λ r l.flip (mirror a) (flip ω))/2

theorem G_regular (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) : Regular Λ (G Λ r l a) :=
  ((rawMark_regular Λ r l a).add ((rawMark_regular _ _ _ _).comp (flip_law Λ))).div 2

theorem G_translate (Λ : ℕ) (r : Rule f) (l : Label f) (a b : Point) (ω : Inputs) :
    G Λ r l a (shift b ω) = G Λ r l (a+b) ω := by
  have hm : mirror (a+b) = mirror a+mirror b := by ext <;> simp [mirror,add_comm]
  simp only [G,rawMark,flip_shift,shift_shift,hm]

theorem G_reflect (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (ω : Inputs) :
    G Λ r l.flip (mirror a) (flip ω) = G Λ r l a ω := by
  have hm : mirror (mirror a) = a := by simp [mirror]
  rw [G,G,hm,Label.flip_flip,Road.flip_flip,add_comm]

theorem G_bounded (h : Scale f n m) (Λ : ℕ) (r : Rule f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Label f) (a : Point) (ω : Inputs), |G Λ r l a ω| ≤ C := by
  obtain ⟨C,hC,hb⟩ := raw_bounded h Λ r
  have he (l : Label f) (a : Point) (ω : Inputs) : |rawMark Λ r l a ω| ≤ C :=
    hb _ _ (l.offset h _)
  refine ⟨C,hC,fun l a ω => ?_⟩
  rw [G,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  apply (abs_add_le _ _).trans
  rw [mul_two]
  exact add_le_add (he _ _ _) (he _ _ _)

theorem G_uses (h : Scale f n m) (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) :
    Uses (box f a 100) (G Λ r l a) := by
  intro ω η he
  have hm : ∀ p ∈ box f (mirror a) 100, Agree (flip ω) (flip η) p := by
    intro p hp
    rw [agree_flip]
    apply he
    simpa only [show mirror (mirror a) = a by simp [mirror]] using
      (box_flip f (mirror a) p 100).mpr hp
  rw [G,G,rawMark_uses h _ _ _ _ ω η he,rawMark_uses h _ _ _ _ _ _ hm]

def remainder (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) :=
  mark Λ l.rule a - G Λ r l a

theorem remainder_regular (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) :
    Regular Λ (remainder Λ r l a) :=
  (mark_regular _ _ _).sub (G_regular _ _ _ _)

theorem near_marks (hΛ : 0 < Λ) (h : Scale f n m) (hb : b ∈ box f a 1)
    (hr : r.mean Λ ≤ β) (hl : l.road.mean Λ ≤ β) (ht : t.road.mean Λ ≤ β) :
    Small Λ (remainder Λ r l a - remainder Λ r t b) (120600*β) := by
  have h₁ := rawMark_small hΛ h hb hr hl ht
  have h₂ := (rawMark_small (l := l.flip) (t := t.flip) hΛ h
    ((box_flip _ _ _ _).mpr hb) hr hl ht).comp (flip_law Λ)
  have hs := (h₁.add h₂).div (by norm_num : (0:ℝ) < 2)
  rw [show (120600*β+120600*β)/2 = 120600*β by ring] at hs
  apply hs.congr_ae ((remainder_regular _ _ _ _).sub (remainder_regular _ _ _ _)).meas
  filter_upwards [l.mark_flip Λ a,t.mark_flip Λ b] with ω h₃ h₄
  simp only [remainder,G,Pi.add_apply,Pi.sub_apply,Function.comp_apply,h₃,h₄]
  ring

/-- The local correction approximates the potential differences at marks in L¹. -/
theorem compare_marks (hΛ : 0 < Λ) (h : Scale f n m) (hb : b ∈ box f a R)
    (hr : r.mean Λ ≤ β) (hl : l.road.mean Λ ≤ β) (ht : t.road.mean Λ ≤ β) :
    Small Λ (remainder Λ r l a - remainder Λ r t b) ((R+1)*120600*β) := by
  induction R generalizing a with
  | zero =>
    simpa only [Nat.cast_zero,zero_add,one_mul] using
      near_marks hΛ h (box_mono h.drift.le (by decide : 0 ≤ 1) hb) hr hl ht
  | succ R ih =>
    obtain ⟨c,hc,hb'⟩ := box_step h.drift.le hb
    have hs := (near_marks (l := l) (t := l) hΛ h hc hr hl hl).add (ih hb')
    rw [sub_add_sub_cancel] at hs
    rw [Nat.cast_succ]
    exact hs.mono (by linarith)

end
end KPZ.Local
