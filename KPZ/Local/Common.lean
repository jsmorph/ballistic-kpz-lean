module

public import KPZ.Local.Linear
public import KPZ.Local.Exterior

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

variable {f : Frame} {Λ n m : ℕ} {a : Point} {r : Rule f} {l : Label f}
  {β : ℝ} {S : Set Point} {ω : Inputs} {u : Vertex}

/-- The road uses the bits in S and private labels.  Its departures lie in S. -/
structure Shared (l : Label f) (a : Point) (S : Set Point) : Prop where
  path : UsesBits S (l.route a).site
  inside : ∀ ω j, (j,(l.route a).site ω j) ∈ S

theorem Shared.anchor (hs : Shared l a S) (k : ℤ) : Shared l (l.anchor a k) S := by
  constructor
  · intro ω η hl hb
    rw [l.route_anchor,l.route_anchor,hs.path ω η hl hb]
  · intro ω j
    rw [l.route_anchor]
    exact hs.inside ω j

theorem Shared.physical (hs : Shared l a S) (Λ : ℕ) (j : ℤ) (d : ℕ) :
    UsesBits S ((l.route a).charge Λ j d) := by
  intro ω η hl hb
  have he := hs.path ω η hl hb
  unfold Route.charge travel
  rw [← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : ω.1 (j+i) ((l.route a).site ω (j+i)) = η.1 (j+i) ((l.route a).site ω (j+i)) :=
    hb _ (hs.inside ω _)
  simp only [stepCost,cost,pay,hx]

theorem bills_telescope (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (d : ℕ) (ω : Inputs) :
    G Λ r l a ω - ∑ i ∈ Finset.range d, bill Λ r l (l.anchor a i) ω =
      G Λ r l (l.anchor a d) ω -
        ∑ i ∈ Finset.range d, (l.route (l.anchor a i)).charge Λ (l.anchor a i).1 f.layers ω := by
  induction d with
  | zero => simp [l.anchor_zero]
  | succ d ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,← sub_sub,ih,bill,Nat.cast_succ,l.anchor_succ]
    ring

theorem common_mark (hΛ : 0 < Λ) (h : Scale f n m) (hr : r.mean Λ ≤ β)
    (hl : l.road.mean Λ ≤ β) (hs : Shared l a S) :
    Small Λ (G Λ r l a - common Λ S (G Λ r l a)) (48481602*β) := by
  have hD := Small.sum (Finset.range 201) (fun i => bill Λ r l (l.anchor a i))
    fun _ _ => bill_small hΛ h hr hl _
  apply (common_error (G_regular _ _ _ _) (G_uses h _ _ _ _) hD ?_).mono
  · rw [Finset.card_range]
    push_cast
    linarith
  intro ω η hm hb
  simp only [Pi.sub_apply,bills_telescope]
  congr 1
  · apply G_uses h
    intro p hp
    have hy : p ∉ box f a 100 := by
      intro hy
      have hp' := hp.1
      have hy' := hy.1
      have := layers_pos h
      simp only [l.anchor_time,Nat.cast_ofNat,abs_le] at hp' hy'
      omega
    exact ⟨hb p (Or.inr hy),congrFun hm p⟩
  · exact Finset.sum_congr rfl fun i _ => (hs.anchor i).physical Λ _ _ ω η hm
      (fun p hp => hb p (Or.inl hp))

theorem Shared.GAt_difference (hs : Shared l a S) (Λ : ℕ) (r : Rule f) (u : Vertex)
    (ω η : Inputs) (hl : ω.2 = η.2) (hb : ∀ p ∈ S, bit p ω = bit p η) :
    GAt Λ r l a u ω - GAt Λ r l a u η =
      (1-fraction f a u) * (G Λ r l a ω-G Λ r l a η) +
        fraction f a u * (G Λ r l (l.next a) ω-G Λ r l (l.next a) η) := by
  have hq := hs.physical Λ a.1 (after u-a.1).toNat ω η hl hb
  unfold Route.charge at hq
  rw [GAt,GAt,toVertex,toVertex,hq,bill,bill,hs.physical Λ a.1 f.layers ω η hl hb]
  ring

theorem common_period (h : Scale f n m) (Λ : ℕ) (r : Rule f) (hs : Shared l a S)
    (u : Vertex) (ω : Inputs) :
    GAt Λ r l a u ω - common Λ S (GAt Λ r l a u) ω =
      (1-fraction f a u) * (G Λ r l a ω-common Λ S (G Λ r l a) ω) +
        fraction f a u * (G Λ r l (l.next a) ω-common Λ S (G Λ r l (l.next a)) ω) := by
  let Y := replaceBits S ω
  let X := fun b η => G Λ r l b ω-G Λ r l b (Y η)
  have he (η : Inputs) :
      GAt Λ r l a u (Y η) = GAt Λ r l a u ω -
        ((1-fraction f a u)*X a η + fraction f a u*X (l.next a) η) := by
    have hx := hs.GAt_difference Λ r u ω (Y η) rfl
      (fun p hp => by simp [Y,replaceBits,bit,hp])
    unfold X
    linarith
  have hm : Measurable Y :=
    (replaceBits_law Λ S).measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨D,_,hd⟩ := G_bounded h Λ r
  have hi (b : Point) : Integrable (fun η => G Λ r l b (Y η)) (inputs Λ) :=
    (integrable_const D).mono' ((G_regular _ _ _ _).meas.comp hm).aestronglyMeasurable
      (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hd _ _ _)
  have hx (b : Point) : Integrable (X b) (inputs Λ) := (integrable_const _).sub (hi b)
  have hx' (b : Point) : (∫ η, X b η ∂inputs Λ) =
      G Λ r l b ω - common Λ S (G Λ r l b) ω := by
    unfold X
    rw [integral_sub (integrable_const _) (hi b),integral_const,probReal_univ,one_smul]
    rfl
  have h₁ := (hx a).const_mul (1-fraction f a u)
  have h₂ := (hx (l.next a)).const_mul (fraction f a u)
  have h₃ : Integrable (fun η => (1-fraction f a u)*X a η + fraction f a u*X (l.next a) η)
      (inputs Λ) := h₁.add h₂
  change GAt Λ r l a u ω - (∫ η, GAt Λ r l a u (Y η) ∂inputs Λ) = _
  simp only [he]
  rw [integral_sub (integrable_const _) h₃,integral_const,probReal_univ,one_smul,
    sub_sub_cancel,integral_add h₁ h₂,integral_const_mul,integral_const_mul,hx',hx']

def commonExpense (Λ : ℕ) (S : Set Point) (r : Rule f) (l : Label f) (a : Point) (R : ℕ)
    (ω : Inputs) :=
  ∑ i ∈ marks (R+1),
    |G Λ r l (l.anchor a i) ω - common Λ S (G Λ r l (l.anchor a i)) ω|

theorem commonExpense_small (hΛ : 0 < Λ) (h : Scale f n m) (hr : r.mean Λ ≤ β)
    (hl : l.road.mean Λ ≤ β) (hs : Shared l a S) (R : ℕ) :
    Small Λ (commonExpense Λ S r l a R) ((marks (R+1)).card * (48481602*β)) := by
  unfold commonExpense
  apply Small.sum
  exact fun i _ => (common_mark hΛ h hr hl (hs.anchor i)).abs

theorem common_window {R : ℕ} (h : Scale f n m) (Λ : ℕ) (r : Rule f) (hs : Shared l a S)
    (hu : Through ((l.route a).site ω) u) (ha : InWindow f a R u) :
    |localValue Λ r l a u ω - common Λ S (localValue Λ r l a u) ω| ≤
      commonExpense Λ S r l a R ω := by
  let i := index f a u
  let E := commonExpense Λ S r l a R ω
  have hi : |i| ≤ R := index_bound (layers_pos h) ha
  rw [abs_le] at hi
  have hb (j : ℤ) (hj : j ∈ marks (R+1)) :
      |G Λ r l (l.anchor a j) ω - common Λ S (G Λ r l (l.anchor a j)) ω| ≤ E :=
    Finset.single_le_sum (f := fun k =>
      |G Λ r l (l.anchor a k) ω - common Λ S (G Λ r l (l.anchor a k)) ω|)
      (fun _ _ => abs_nonneg _) hj
  have h₁ := hb i (by rw [mem_marks,abs_le]; omega)
  have h₂ := hb (i+1) (by rw [mem_marks,abs_le]; omega)
  rw [l.anchor_succ] at h₂
  have ht := (Label.visit_index (layers_pos h) hu).fraction_range (layers_pos h)
  have hp := sub_nonneg.mpr ht.2
  rw [localValue,common_period h Λ r (hs.anchor i)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg ht.1]
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ hp) (mul_le_mul_of_nonneg_left h₂ ht.1)).trans
  unfold E
  exact le_of_eq (by ring)

theorem common_translate_value {T : Set Point} (Λ : ℕ) (r : Rule f) (l : Label f)
    (a b : Point) (hs : ∀ p, p ∈ T ↔ p+b ∈ S) (u : Vertex) (ω : Inputs) :
    common Λ S (localValue Λ r l (a+b) (u.shift b)) ω =
      common Λ T (localValue Λ r l a u) (shift b ω) := by
  rw [common_translate (localValue_regular _ _ _ _ _).meas Λ b hs]
  exact congrArg (fun F => common Λ S F ω) (funext (localValue_translate _ _ _ _ _ _))

theorem common_reflect_value {T : Set Point} (Λ : ℕ) (r : Rule f) (l : Label f)
    (a : Point) (hs : ∀ p, p ∈ T ↔ mirror p ∈ S) (u : Vertex) (ω : Inputs) :
    common Λ T (localValue Λ r l.flip (mirror a) u.flip) (flip ω) =
      common Λ S (localValue Λ r l a u) ω := by
  rw [common_reflect (localValue_regular _ _ _ _ _).meas Λ hs]
  exact congrArg (fun F => common Λ S F ω) (funext (localValue_reflect _ _ _ _ _))

end
end KPZ.Local
