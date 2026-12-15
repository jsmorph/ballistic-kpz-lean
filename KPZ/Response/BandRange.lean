module

public import KPZ.Response.BandEstimate
public import KPZ.Response.ReadBoxes

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

variable {S : Set ℝ} {y : Input} {u t a b W L : ℝ}
    {x : ℤ} {r q w v : List Move} {B D : Box}

theorem Mesh.cut_path (h : Mesh S y) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b)
    (p : Path (read y a b B) x (r++q)) :
    ∃ d ∈ S, a ≤ d ∧ d ≤ b ∧ Path (read y a d B) x r ∧
      Path (read y d b B) (endpoint x r) q := by
  obtain ⟨s,z,hz,hr,hq⟩ := p.split_moves
  obtain ⟨f,n,hf,h₁,h₂,hs,hl⟩ := h.steps ha hb hab B
  let g := fun j => (read y a (f j) B).length
  have hg : g 0 = 0 := by simp [g,h₁,h.empty ha]
  have he (j) (hj : j < n) : g (j+1) ≤ g j + 1 := by
    have ha' : a ≤ f j := h₁.ge.trans (hf (Nat.zero_le j))
    unfold g
    rw [h.append ha (hs j) (hs _) ha' (hf j.le_succ),List.length_append]
    exact Nat.add_le_add_left (hl j hj) _
  have hv : s.length ≤ g n := by simp [g,h₂,hz]
  obtain ⟨j,hj,hj'⟩ := Range.discrete_intermediate hg he hv
  have hu : a ≤ f j := h₁.ge.trans (hf (Nat.zero_le j))
  have ht : f j ≤ b := (hf hj).trans h₂.le
  rw [h.append ha (hs j) hb hu ht] at hz
  obtain ⟨he₁,he₂⟩ := List.append_inj hz hj'
  exact ⟨_,hs j,hu,ht,he₁.symm ▸ hr,he₂.symm ▸ hq⟩

theorem Margin.short (h : Margin S D u t W L y) (hy : Mesh S y) (hl : 0 ≤ L)
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ≤ a) (hab : a ≤ b) (ht : b ≤ t)
    (hB : B ⊆ D) (hi : inside B x (r++w++q))
    (hp : Path (read y a b B) x (r++w++q)) (he : 0 < earned a b (r++w++q)) :
    travel w < W := by
  obtain ⟨e,h₁,h₂,h₃,h₄,hq⟩ := hy.cut_path ha hb hab hp
  obtain ⟨d,hd,ha',hd',hr,hw⟩ := hy.cut_path ha h₁ h₂ h₄
  have hh := (h a ha d hd hu ha' (hd'.trans (h₃.trans ht)) x (hB hi.start) B hB r hr).1
  have hi' : endpoint x r ∈ B := inside.cut (u := r) (v := w++q)
    (by rwa [← List.append_assoc])
  have hf := (h e h₁ b hb (hu.trans h₂) h₃ ht _ (hB hi.cut) B hB q hq).1
  by_contra! hn
  have hg := (h d hd e h₁ (hu.trans ha') hd' (h₃.trans ht) _ (hB hi') B hB w hw).2 hn
  rw [earned_append a e b,earned_append a d e] at he
  linarith only [hh,hf,hg,hl,he]

theorem Margin.diameter (h : Margin S D u t W L y) (hy : Mesh S y) (hl : 0 ≤ L)
    (ha : a ∈ S) (hb : b ∈ S) (hu : u ≤ a) (hab : a ≤ b) (ht : b ≤ t)
    (hB : B ⊆ D) (hi : inside B x w) (hp : Path (read y a b B) x w)
    (he : 0 < earned a b w) (hr : r <+: w) (hq : q <+: w) :
    |(endpoint x q:ℝ)-endpoint x r| < W := by
  have hh (r q : List Move) (h₁ : r <+: q) (h₂ : q <+: w) :
      |(endpoint x q:ℝ)-endpoint x r| < W := by
    obtain ⟨l,rfl⟩ := h₁
    obtain ⟨f,rfl⟩ := h₂
    rw [endpoint_append,displacement]
    exact h.short hy hl ha hb hu hab ht hB hi hp he
  rcases List.prefix_or_prefix_of_prefix hr hq with h₁|h₁
  · exact hh r q h₁ hq
  rw [abs_sub_comm]
  exact hh q r h₁ hr

/-- Inserting rings as stays preserves all original positions. -/
theorem insert_path {s t : History} (hp : Path s x w) (h : s.Sublist t) :
    ∃ v, Path t x v ∧ endpoint x v = endpoint x w ∧ score w ≤ score v ∧
      ∀ E, inside E x v → inside E x w := by
  induction h generalizing x w with
  | slnil => exact ⟨w,hp,rfl,le_rfl,fun _ hi => hi⟩
  | cons i _ ih =>
    obtain ⟨v,hv,he,hs,hi⟩ := ih hp
    by_cases hj : i = x
    · subst i
      exact ⟨Move.stay::v,.act .stay hv,he,by simp [score,Move.reward]; omega,
        fun E h => hi E h.2⟩
    exact ⟨v,.skip hj hv,he,hs,hi⟩
  | cons_cons i _ ih =>
    cases hp with
    | skip hj hp =>
      obtain ⟨v,hv,he,hs,hi⟩ := ih hp
      exact ⟨v,.skip hj hv,he,hs,hi⟩
    | act m hp =>
      obtain ⟨v,hv,he,hs,hi⟩ := ih hp
      exact ⟨m::v,.act m hv,he,Nat.add_le_add_left hs _,fun E h => ⟨h.1,hi E h.2⟩⟩

end Band

end Coordinates

end Response

end
end KPZ
