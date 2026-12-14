module

public import KPZ.Local.Signed
public import KPZ.Local.Detour

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

structure Label (f : Frame) where
  road : Rule f
  negative : Bool

variable {f g : Frame} {Λ n m : ℕ} {a b : Point} {β : ℝ}

def Label.frame (l : Label f) := if l.negative then f.flip else f

def Label.rule (l : Label f) : Rule l.frame :=
  match l with
  | ⟨r,false⟩ => r
  | ⟨r,true⟩ => r.flip

def Label.flip (l : Label f) : Label f := ⟨l.road,!l.negative⟩

@[simp] theorem Label.flip_flip (l : Label f) : l.flip.flip = l := by simp [flip]

theorem Label.flip_site (l : Label f) (ω : Inputs) (j : ℤ) :
    l.flip.rule.site (Road.flip ω) j = -l.rule.site ω j := by
  rcases l with ⟨r,_|_⟩
  · change -r.site (Road.flip (Road.flip ω)) j = -r.site ω j
    rw [Road.flip_flip]
  · exact (neg_neg _).symm

theorem Label.site_flip (l : Label f) (a : Point) (ω : Inputs) (j : ℤ) :
    (l.flip.rule.atPoint (mirror a)).site (Road.flip ω) j = -(l.rule.atPoint a).site ω j := by
  simp only [Rule.atPoint,← flip_shift,l.flip_site]
  simp only [mirror,neg_add]

theorem Label.mean (l : Label f) (Λ : ℕ) : l.rule.mean Λ = l.road.mean Λ := by
  rcases l with ⟨r,_|_⟩
  · rfl
  · exact r.mean_flip Λ

theorem Label.control (l : Label f) (h : Scale f n m) (hb : b ∈ box f a 1) :
    Controls (box f a 30) (l.rule.atPoint b) (a.1-4*f.layers) (8*f.layers) := by
  rcases l with ⟨r,_|_⟩
  · exact scale_controls h r hb
  · exact scale_controls_flip h r.flip hb

theorem Label.mark_site (l : Label f) (h : Scale f n m) (a : Point) :
    Uses (box f a 100) (fun ω => (l.rule.atPoint a).site ω a.1) ∧
      ∀ ω, (a.1,(l.rule.atPoint a).site ω a.1) ∈ box f a 30 := by
  have hu := l.control h (mem_box h.drift.le a 1) a.1 (by omega) (by omega)
  exact ⟨hu.1.mono (box_mono h.drift.le (by decide)),hu.2⟩

theorem Label.offset (l : Label f) (h : Scale f n m) (ω : Inputs) :
    |l.rule.site ω 0| ≤ f.drift := by
  have he := h.radius
  have hx : |(l.rule.site ω 0:ℝ)| ≤ f.radius := by
    have hf : l.frame.radius = f.radius := by unfold frame; split <;> rfl
    simpa [hf] using (l.rule.tracks ω 0)
  rw [← Int.cast_abs] at hx
  exact_mod_cast hx.trans he

theorem integral_mark (r : Rule g) (hΛ : 0 < Λ) (a : Point) :
    (∫ ω, mark Λ r a ω ∂inputs Λ) = ∫ ω, r.mark Λ 0 ω ∂inputs Λ := by
  unfold mark
  have hi : Integrable (fun ω : Inputs => potential Λ a ω.1) (inputs Λ) :=
    (Road.bits_law Λ).integrable_comp_of_integrable (integrable_potential _ _)
  have hj : Integrable (fun ω => r.mark Λ 0 (shift a ω)) (inputs Λ) :=
    (shift_law Λ a).integrable_comp_of_integrable (r.mark_regular _ _).2
  rw [integral_congr_ae (r.atPoint_mark _ _ _),sub_self,integral_add hj hi,
    integral_preserving (shift_law Λ a) (r.mark_regular _ _).1,
    integral_preserving (Road.bits_law Λ) (measurable_potential _ _),integral_potential hΛ,add_zero]

theorem reference_mean (r : Rule g) (hΛ : 0 < Λ) (a b : Point) :
    (∫ ω, (mark Λ r a - mark Λ r b) ω ∂inputs Λ) = 0 := by
  simp only [Pi.sub_apply]
  have hi (p : Point) : Integrable (mark Λ r p) (inputs Λ) := (mark_regular _ _ _).int
  rw [integral_sub (hi a) (hi b),
    integral_mark r hΛ,integral_mark r hΛ,sub_self]

theorem parallel (hΛ : 0 < Λ) (h : Scale f n m) (hb : b ∈ box f a 1)
    {r t : Rule f} (hr : r.mean Λ ≤ β) (ht : t.mean Λ ≤ β) :
    Approx Λ (box f a 40) (mark Λ r a-mark Λ t b) (50*β) := by
  have h₁ := transverse hΛ h (mem_box h.drift.le a 1) hr (by rw [r.mean_flip]; exact hr :
    r.flip.mean Λ ≤ β)
  have h₂ := transverse hΛ h (box_symm hb) ht (by rw [r.mean_flip]; exact hr :
    r.flip.mean Λ ≤ β)
  have hu : box f b 30 ⊆ box f a 40 :=
    fun _ hp => box_mono h.drift.le (by decide : 1+30 ≤ 40) (box_add hb hp)
  have he := (h₁.enlarge (box_mono h.drift.le (by decide : 30 ≤ 40))).sub (h₂.enlarge hu)
  rw [show 25*β+25*β = 50*β by ring] at he
  exact he.congr fun ω => by simp only [Pi.sub_apply]; ring

theorem Label.at_reference (hΛ : 0 < Λ) (h : Scale f n m)
    {r : Rule f} {l : Label f} (hr : r.mean Λ ≤ β) (hl : l.road.mean Λ ≤ β) (a : Point) :
    Approx Λ (box f a 40) (mark Λ l.rule a-mark Λ r a) (50*β) := by
  rcases l with ⟨t,_|_⟩
  · exact parallel hΛ h (mem_box h.drift.le _ _) hl hr
  · have ht : t.flip.mean Λ ≤ β := by rw [t.mean_flip]; exact hl
    have he := (transverse hΛ h (mem_box h.drift.le a 1) hr ht).neg
    rw [neg_sub] at he
    exact (he.enlarge (box_mono h.drift.le (by decide : 30 ≤ 40))).mono
      (by linarith [r.mean_nonneg hΛ])

theorem layers_pos (h : Scale f n m) : 0 < f.layers := by
  by_contra! h₀
  have he := h.winds
  rw [show f.layers = 0 by omega,Nat.cast_zero,mul_zero] at he
  linarith [h.drift_real]

theorem residual_near (hΛ : 0 < Λ) (h : Scale f n m) (hb : b ∈ box f a 1)
    {r : Rule f} {l t : Label f} (hr : r.mean Λ ≤ β)
    (hl : l.road.mean Λ ≤ β) (ht : t.road.mean Λ ≤ β) :
    Small Λ (residual Λ f (mark Λ r) a (mark Λ l.rule a) -
      residual Λ f (mark Λ r) b (mark Λ t.rule b)) (120600*β) := by
  have he := compare_near (layers_pos h) h.drift hb
    (fun _ _ hu => parallel hΛ h hu hr hr) (reference_mean r hΛ)
    (Label.at_reference hΛ h hr hl a) (Label.at_reference hΛ h hr ht b)
  rwa [show 2412*(50*β) = 120600*β by ring] at he

end
end KPZ.Local
