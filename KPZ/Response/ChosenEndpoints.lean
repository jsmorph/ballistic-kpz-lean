module

public import KPZ.Response.TerminalContact
public import KPZ.Response.ChoicePanels

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals Calibration Fields Diameter

namespace Meeting

open Exposure

variable {ω : Slice} {x y z : ℤ} {w u : List Move} {r : History}

theorem selected_stable (hc : Consistent ω) (hd : FiniteDepth ω x) (h : LastEnd x z ω) :
    ∀ᶠ B : Box in atTop, ∀ w, Selected 0 x w (ω B) →
      score w = seed x ω ∧ endpoint x w = z := by
  obtain ⟨D,v,hp,he,hs⟩ := score_has_path h.1
  filter_upwards [eventually_ge_atTop D] with B hB w hw
  obtain ⟨u,hu,he',hs',_⟩ := hp.insert (hc.sublist hB)
  obtain ⟨hk,hl⟩ := hw.free
  have h₁ := hd.le_seed B
  have h₂ := hu.le_best
  have h₃ : score w = seed x ω := by omega
  refine ⟨h₃,le_antisymm (h.2 _ ?_) (by rw [← he,← he']; exact hl u hu (by omega))⟩
  obtain ⟨k,hk',hk''⟩ := score_above ((Reversal.score_threshold hd
    (y := endpoint x w)).mpr ⟨B,w,hw.1,rfl,h₃.ge⟩)
  have h₄ := (passageScore_eq.mp hk').le_seed hd
  exact hk'.trans (congrArg _ (le_antisymm h₄ hk''))

theorem selected_meet (hw : Selected 0 x w r) (hu : Selected 0 y u r)
    (hm : Meets x w y u r) : endpoint x w = endpoint y u := by
  obtain ⟨p,s,a,b,c,d,z,rfl,rfl,rfl,ha,hc,h₁,h₂,hb,hd⟩ := hm
  have h₃ := ha.append (q := d) (s := s) (by rwa [h₁])
  have h₄ := hc.append (q := b) (s := s) (by rwa [h₂])
  obtain ⟨hx,hx'⟩ := hw.free
  obtain ⟨hy,hy'⟩ := hu.free
  have hl := h₃.le_best
  have hr := h₄.le_best
  simp only [score_append] at hx hy hl hr
  have hx'' := hx' _ h₃ (by rw [score_append]; omega)
  have hy'' := hy' _ h₄ (by rw [score_append]; omega)
  simp only [endpoint_append,h₁,h₂] at hx'' hy'' ⊢
  exact le_antisymm hy'' hx''

variable {n : ℕ} {W U : Itinerary n} {R : Sequence n}

theorem meet_joined (hw : Follows x W R) (hu : Follows y U R) (i : Fin n)
    (hm : Meets (site x W i) (W i) (site y U i) (U i) (R i)) :
    Meets x (joined W) y (joined U) (joined R) := by
  induction n generalizing x y with
  | zero => exact i.elim0
  | succ n ih =>
    rw [joined_succ,joined_succ,joined_succ]
    obtain ⟨hw₀,hw₁⟩ := follows_succ.mp hw
    obtain ⟨hu₀,hu₁⟩ := follows_succ.mp hu
    cases i using Fin.cases with
    | zero => exact hm.append hw₁.path hu₁.path
    | succ i =>
      rw [site_succ,site_succ] at hm
      exact .prepend hw₀ hu₀ (ih hw₁ hu₁ i hm)

theorem separate (hw : R ∈ choice 0 x W) (hu : R ∈ choice 0 y U)
    (h : endpoint x (joined W) ≠ endpoint y (joined U)) (i : Fin n) :
    ¬Meets (site x W i) (W i) (site y U i) (U i) (R i) :=
  fun hm => h (selected_meet hw.2 hu.2 (meet_joined hw.1 hu.1 i hm))

end Meeting

end Response

end
end KPZ
