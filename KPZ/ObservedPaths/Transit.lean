module

public import KPZ.ObservedPaths.Across

@[expose] public section

namespace KPZ.ObservedPaths

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Intervals Response Response.Exposure Response.Meeting

variable {x y z i j k : ℤ} {a b : Move} {w u p q : List Move} {r s : History}
  {B : Box} {ω : Slice} {t N : ℝ≥0} {ξ : Timeline} {n : ℕ}

open Response.Marks (Tame level)
variable {α β : Slice} {f : ℤ → ℝ} {J : Prices}

structure Transit (x : ℤ) (f : ℤ → ℝ) (α ω β : Slice) (p w q : List Move) : Prop where
  left : Segment α x p
  middle : Segment ω (endpoint x p) w
  right : Segment β (endpoint (endpoint x p) w) q
  selected : Wins (fromTarget x f) x (p ++ (w ++ q)) (across α ω β)

namespace Transit

variable {p' q' : List Move}

theorem paid (h : Transit x f α ω β p w q) (ha : Tame (level α) α) (hb : Tame (level β) β) :
    (prices x α β f).entry (endpoint x p) = (score p : ℝ) ∧
    (prices x α β f).exit (endpoint (endpoint x p) w) = value f (endpoint (endpoint x p) w) q := by
  have h₁ := entry_le (β := β) (f := f) ha h.left
  have h₂ := exit_le (α := α) (x := x) (f := f) hb h.right
  obtain ⟨p',hp',he,hp⟩ := entry_exists (β := β) (f := f) ha (starts_mem ha h.left)
  obtain ⟨q',hq',hq⟩ := exit_exists (α := α) (x := x) (f := f) hb (endpoint (endpoint x p) w)
  have hv := h.selected.optimum
  have hw := hv.2.2 x hv.1 _ (segment_append hp'
    (show Segment ω (endpoint x p') w by rw [he]; exact h.middle) (q := q') (by rwa [he]))
  rw [total_fromTarget,total_fromTarget,he,← hp,← hq] at hw
  constructor <;> linarith

theorem total (h : Transit x f α ω β p w q) (ha : Tame (level α) α) (hb : Tame (level β) β) :
    (fromTarget x f).total x (p ++ (w ++ q)) = (prices x α β f).total (endpoint x p) w := by
  rw [total_fromTarget]
  change _ = (prices x α β f).entry _ + ((score w : ℝ) + (prices x α β f).exit _)
  rw [(h.paid ha hb).1,(h.paid ha hb).2]

theorem dominates (h : Transit x f α ω β p w q) (ha : Tame (level α) α) (hb : Tame (level β) β)
    (hy : y ∈ (prices x α β f).starts) (hu : Segment ω y u) :
    (prices x α β f).total y u ≤ (prices x α β f).total (endpoint x p) w := by
  obtain ⟨p',hp',he,hp⟩ := entry_exists ha hy
  obtain ⟨q',hq',hq⟩ := exit_exists (α := α) (x := x) (f := f) hb (endpoint y u)
  have hv := h.selected.optimum
  have hw := hv.2.2 x hv.1 _ (segment_append hp'
    (show Segment ω (endpoint x p') u by rwa [he]) (q := q') (by rwa [he]))
  rw [h.total ha hb,total_fromTarget,he,← hp,← hq] at hw
  exact hw

theorem earliest (h : Transit x f α ω β p w q) (ha : Tame (level α) α) (hb : Tame (level β) β)
    (hy : y ∈ (prices x α β f).starts) (hu : Segment ω y u)
    (ht : (prices x α β f).total y u = (prices x α β f).total (endpoint x p) w) :
    endpoint x p ≤ y := by
  obtain ⟨p',hp',he,hp⟩ := entry_exists ha hy
  obtain ⟨q',hq',hq⟩ := exit_exists (α := α) (x := x) (f := f) hb (endpoint y u)
  have hv := segment_append hp'
    (show Segment ω (endpoint x p') u by rwa [he]) (q := q') (by rwa [he])
  obtain ⟨B,hw,hl,hr,hv⟩ := (h.selected.and (Filter.Eventually.and h.left
    (Filter.Eventually.and hp' hv))).exists
  have hg : Maximal (fromTarget x f) x (p' ++ (u ++ q')) (across α ω β B) := by
    refine ⟨hw.1,hv,?_⟩
    intro y hy v hv
    apply (hw.maximal.2.2 y hy v hv).trans
    rw [h.total ha hb,total_fromTarget,he,← hp,← hq]
    exact ht.ge
  exact (hw.left (r := α B) (s := ω B ++ β B) hg hl hr).trans he.le

end Transit

end
end KPZ.ObservedPaths
