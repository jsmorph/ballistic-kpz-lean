module

public import KPZ.Local.Period

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Vertex

variable {f : Frame} {Λ n m : ℕ} {a b : Point} {r : Rule f} {l t : Label f} {ω : Inputs}
  {u v : Vertex}

def fraction (f : Frame) (a : Point) (u : Vertex) :=
  ((u.height:ℝ)-2*a.1)/(2*f.layers)

def GAt (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (u : Vertex) (ω : Inputs) :=
  G Λ r l a ω + toVertex Λ ω.1 ((l.route a).site ω) a.1 u -
    fraction f a u * bill Λ r l a ω

theorem Label.Visits.fraction_range (h : l.Visits a ω u) (hf : 0 < f.layers) :
    fraction f a u ∈ Set.Icc (0:ℝ) 1 := by
  have h₁ : 2*(a.1:ℝ) ≤ u.height := by exact_mod_cast h.2.1
  have h₂ : (u.height:ℝ) ≤ 2*(a.1+f.layers) := by exact_mod_cast h.2.2
  unfold fraction
  rw [Set.mem_Icc,div_le_iff₀ (by positivity)]
  exact ⟨div_nonneg (sub_nonneg.mpr h₁) (by positivity),by linarith⟩

theorem fraction_first (l : Label f) (a : Point) (ω : Inputs) :
    fraction f a (l.vertex a ω) = 0 := by simp [fraction,Label.vertex,Vertex.height]

theorem fraction_last (l : Label f) (hf : 0 < f.layers) (a : Point) (ω : Inputs) :
    fraction f a (l.vertex (l.next a) ω) = 1 := by
  rw [l.vertex_next,fraction,div_eq_iff (by positivity)]
  simp only [Vertex.height,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
  ring

theorem GAt_first (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (ω : Inputs) :
    GAt Λ r l a (l.vertex a ω) ω = G Λ r l a ω := by
  rw [GAt,fraction_first,Label.vertex,toVertex_start]
  ring

theorem GAt_last (Λ : ℕ) (r : Rule f) (l : Label f) (hf : 0 < f.layers) (a : Point) (ω : Inputs) :
    GAt Λ r l a (l.vertex (l.next a) ω) ω = G Λ r l (l.next a) ω := by
  rw [GAt,fraction_last l hf,l.vertex_next,toVertex_end,bill,Route.charge]
  ring

theorem Label.Visits.along (hu : l.Visits a ω u) (hv : l.Visits a ω v) (he : u.height ≤ v.height)
    (Λ : ℕ) (r : Rule f) :
    ∃ q, Along Λ ω.1 ((l.route a).site ω) u v q ∧
      q - GAt Λ r l a v ω + GAt Λ r l a u ω =
        (fraction f a v-fraction f a u)*bill Λ r l a ω := by
  refine ⟨_,hu.1.along hv.1 _ _ ((l.route a).steps ω) hu.2.1 he,?_⟩
  unfold GAt
  ring

theorem interpolated_error (hΛ : 0 < Λ) (hf : 0 < f.layers) (r : Rule f) (l : Label f) (a : Point) :
    ∀ᵐ ω ∂inputs Λ, ∀ u, l.Visits a ω u →
      |(correction Λ u ω.1 - GAt Λ r l a u ω) - remainder Λ r l a ω| ≤
        (l.route a).defect Λ a.1 f.layers ω + |bill Λ r l a ω| := by
  filter_upwards [(Road.bits_law Λ).quasiMeasurePreserving.ae (potential_steps hΛ)]
    with ω hw u hu
  obtain ⟨q,hq,hq'⟩ := (l.visits_first a ω).along hu hu.2.1 Λ r
  obtain ⟨p,hp,hp'⟩ := hu.along (l.visits_last a ω)
    (by rw [l.vertex_next]; exact hu.2.2) Λ r
  rw [GAt_first,fraction_first,sub_zero] at hq'
  rw [GAt_last _ _ _ hf,fraction_last _ hf] at hp'
  have h₁ := hq.bound hw
  have h₂ := hp.bound hw
  have h₃ := hu.fraction_range hf
  have h₄ : |fraction f a u * bill Λ r l a ω| ≤ |bill Λ r l a ω| := by
    rw [abs_mul,abs_of_nonneg h₃.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h₃.2
  have h₅ := bill_eq Λ r l a ω
  simp only [remainder,Pi.sub_apply,l.mark_eq] at h₅ ⊢
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h₄).1,(abs_le.mp h₄).2]

theorem bill_regular (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) :
    Regular Λ (bill Λ r l a) :=
  ((charge_regular _ _ _ _).sub (G_regular _ _ _ _)).add (G_regular _ _ _ _)

theorem GAt_regular (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (u : Vertex) :
    Regular Λ (GAt Λ r l a u) := by
  have ht := charge_regular (l.route a) Λ a.1 (after u-a.1).toNat
  have ht' : Regular Λ (fun ω => toVertex Λ ω.1 ((l.route a).site ω) a.1 u) :=
    ht.sub ⟨measurable_const,integrable_const _⟩
  have hb := bill_regular Λ r l a
  exact ((G_regular _ _ _ _).add ht').sub
    ⟨hb.meas.const_mul _,hb.int.const_mul _⟩

theorem GAt_uses (h : Scale f n m) (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point)
    (hu : u.height ≤ 2*(a.1+f.layers)) :
    Uses (box f a 101) (GAt Λ r l a u) := by
  intro ω η he
  have hh : a.1+↑(after u-a.1).toNat ≤ a.1+f.layers := by
    cases u <;> simp only [after,Vertex.height] at * <;> omega
  have h₁ := (((l.control_period h a).short le_rfl hh).charge Λ).mono
    (box_mono h.drift.le (by decide : 30 ≤ 101)) ω η he
  have h₂ := (G_uses h Λ r l a).mono (box_mono h.drift.le (by decide : 100 ≤ 101)) ω η he
  unfold Route.charge at h₁
  rw [GAt,GAt,toVertex,toVertex,h₁,h₂,bill_uses h Λ r l a ω η he]

end
end KPZ.Local
