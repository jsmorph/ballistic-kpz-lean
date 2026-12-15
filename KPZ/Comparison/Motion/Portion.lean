module

public import KPZ.Comparison.Motion.Gap

@[expose] public section

namespace KPZ.Comparison.Motion

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Fields Intervals Endpoint Shape

variable {q r z x y p v w b α ε η δ D M A H C R K L U E B P F G : ℝ} {t h T n s : ℝ≥0}
  {i j k o : ℤ} {ω : Slice} {ρ : Timeline} {S : Set ℝ} {a d e f g u : ℝ}
  {V : Set ℝ} {s₀ t₀ Δ : ℝ} {X Y : ℤ}

structure Portion (S : Set ℝ) (a d e f : ℝ) (i o j k : ℤ) (Δ : ℝ) (ρ : Timeline) : Prop where
  left : e ∈ S
  right : f ∈ S
  time : e < f
  before : Route a e i j ρ
  path : reaches false (ρ (e,f)) j k
  after : Route f d k o ρ
  bound : passage a e i j ρ + passage e f j k ρ + passage f d k o ρ ≤ passage a d i o ρ + Δ

theorem Portion.mono (h : Portion S a d e f i o j k Δ ρ) (hs : S ⊆ V) :
    Portion V a d e f i o j k Δ ρ :=
  ⟨hs h.left,hs h.right,h.time,h.before,h.path,h.after,h.bound⟩

theorem Portion.slab (h : Portion S a d e f i o j k Δ ρ) (hp : Problem S n A a d i o ρ) :
    Slab S n e f := hp.sub h.left h.right h.before.time h.time h.after.time

theorem Portion.sites (h : Portion S a d e f i o j k Δ ρ) (hp : Problem S n A a d i o ρ)
    (hc : Coherent S ρ) (hl : Localized S n A R ρ) (hΔ : Δ ≤ 2*beta n) :
    Near n R j ∧ Near n R k := by
  have ho := (hl hp).2.2
  have hx := Route.strict h.time h.path
  obtain ⟨h₁,h₂⟩ := hx.append h.after hc h.left h.right hp.finish
  obtain ⟨h₃,h₄⟩ := h.before.append hx hc hp.start h.left h.right
  exact ⟨ho e h.left j h.before h₁ (by linarith only [h.bound,h₂,hΔ]),
    ho f h.right k h₃ h.after (by linarith only [h.bound,h₄,hΔ])⟩

theorem Portion.total (h : Portion S a d e f i o j k Δ ρ) (hc : Coherent S ρ)
    (ha : a ∈ S) (hd : d ∈ S) :
    passage a d i o ρ ≤ passage a e i j ρ + passage e f j k ρ + passage f d k o ρ := by
  obtain ⟨h₁,h₂⟩ := h.before.append (Route.strict h.time h.path) hc ha h.left h.right
  exact (h₁.append h.after hc ha h.right hd).2.trans (add_le_add h₂ le_rfl)

structure Expansion (K : ℝ) (h : Portion S a d e f i o j k Δ ρ) where
  start : ℝ
  finish : ℝ
  x : ℤ
  y : ℤ
  parent : Portion S a d start finish i o x y Δ ρ
  length : finish-start = K*(f-e)
  first : ℝ
  last : ℝ
  u : ℤ
  v : ℤ
  left : first ∈ S
  right : last ∈ S
  before : a ≤ first
  after : last ≤ d
  time : first < last
  rest : reaches false (ρ (first,last)) u v
  span : last-first = finish-start-(f-e)
  diff : (v:ℝ)-u = ((y:ℝ)-x)-((k:ℝ)-j)
  attached : u = k ∨ v = j
  price : passage e f j k ρ + passage first last u v ρ ≤ passage start finish x y ρ + Δ

theorem Portion.grow_right (h : Portion S a d e f i o j k Δ ρ)
    (hc : Coherent S ρ) (ha : a ∈ S) (hd : d ∈ S) (hu : u ∈ S)
    (h₀ : f < u) (h₁ : u ≤ d) (h₂ : u-e = K*(f-e)) : Nonempty (Expansion K h) := by
  obtain ⟨X,h₃,h₄,h₅⟩ := h.after.split hc h.right hu hd h₀.le h₁
  obtain ⟨h₆,h₇⟩ := (Route.strict h.time h.path).append h₃ hc h.left h.right hu
  have h' : Portion S a d e u i o j X Δ ρ :=
    ⟨h.left,hu,h.time.trans h₀,h.before,h₆.path,h₄,by linarith only [h.bound,h₅,h₇]⟩
  exact ⟨⟨e,u,j,X,h',h₂,f,u,k,X,h.right,hu,h.before.time.trans h.time.le,h₁,h₀,
    h₃.path,by ring,by ring,Or.inl rfl,by linarith only [h.bound,h₅,h'.total hc ha hd]⟩⟩

theorem Portion.grow_left (h : Portion S a d e f i o j k Δ ρ)
    (hc : Coherent S ρ) (ha : a ∈ S) (hd : d ∈ S) (hu : u ∈ S)
    (h₀ : u < e) (h₁ : a ≤ u) (h₂ : f-u = K*(f-e)) : Nonempty (Expansion K h) := by
  obtain ⟨X,h₃,h₄,h₅⟩ := h.before.split hc ha hu h.left h₁ h₀.le
  obtain ⟨h₆,h₇⟩ := h₄.append (Route.strict h.time h.path) hc hu h.left h.right
  have h' : Portion S a d u f i o X k Δ ρ :=
    ⟨hu,h.right,h₀.trans h.time,h₃,h₆.path,h.after,by linarith only [h.bound,h₅,h₇]⟩
  exact ⟨⟨u,f,X,k,h',h₂,u,e,X,j,hu,h.left,h₁,h.time.le.trans h.after.time,h₀,
    h₄.path,by ring,by ring,Or.inr rfl,by linarith only [h.bound,h₅,h'.total hc ha hd]⟩⟩

end
end KPZ.Comparison.Motion
