module

public import KPZ.Local.Knots

@[expose] public section

namespace KPZ.Local

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road

variable {f : Frame} {Λ n m R : ℕ} {a b : Point} {r : Rule f} {l t : Label f}
  {β : ℝ} {ω : Inputs} {u : Vertex}

theorem Small.sum {ι : Type*} (s : Finset ι) (F : ι → Inputs → ℝ)
    (h : ∀ i ∈ s, Small Λ (F i) β) :
    Small Λ (fun ω => ∑ i ∈ s, F i ω) (s.card*β) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact ⟨⟨measurable_const,integrable_const _⟩,by simp⟩
  | @insert i s hi ih =>
    have ht := (h i (Finset.mem_insert_self _ _)).add (ih
      (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact ht.congr fun ω => by rw [Finset.sum_insert hi]; rfl

def marks (R : ℕ) : Finset ℤ := Finset.Icc (-(R:ℤ)) R

theorem card_marks (R : ℕ) : (marks R).card = 2*R+1 := by
  rw [marks,Int.card_Icc]
  omega

theorem mem_marks {i : ℤ} : i ∈ marks R ↔ |i| ≤ R := by rw [marks,Finset.mem_Icc,abs_le]

theorem index_mem (hf : 0 < f.layers) (hu : InWindow f a R u) : index f a u ∈ marks R :=
  mem_marks.mpr (index_bound hf hu)

def region (l : Label f) (a : Point) (R : ℕ) : Set Point :=
  ⋃ i ∈ marks R, box f (l.anchor a i) 107

theorem box_subset_region (l : Label f) (a : Point) {i : ℤ} (hi : i ∈ marks R) :
    box f (l.anchor a i) 107 ⊆ region l a R :=
  fun _ hp => Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hp⟩⟩

theorem region_subset_box (l : Label f) (hd : 0 ≤ f.drift) (a : Point) (R : ℕ) :
    region l a R ⊆ box f a (R+107) := by
  intro p hp
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
  obtain ⟨hi,hp⟩ := Set.mem_iUnion.mp hi
  exact box_add (l.anchor_near hd a (mem_marks.mp hi)) hp

theorem localValue_window (h : Scale f n m) (Λ : ℕ) (r : Rule f) (l : Label f)
    (hu : InWindow f a R u) : Uses (region l a R) (localValue Λ r l a u) :=
  (localValue_uses h _ _ _ _ _).mono ((box_mono h.drift.le (by decide : 101 ≤ 107)).trans
    (box_subset_region _ _ (index_mem (layers_pos h) hu)))

def expense (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (R : ℕ) (ω : Inputs) :=
  ∑ i ∈ marks R, |bill Λ r l (l.anchor a i) ω|

theorem expense_small (hΛ : 0 < Λ) (h : Scale f n m) (hr : r.mean Λ ≤ β)
    (hl : l.road.mean Λ ≤ β) (a : Point) (R : ℕ) :
    Small Λ (expense Λ r l a R) ((marks R).card*(120601*β)) :=
  Small.sum _ (fun i ω => |bill Λ r l (l.anchor a i) ω|) fun _ _ =>
    (bill_small hΛ h hr hl _).abs

theorem expense_nonneg (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (R : ℕ) (ω : Inputs) :
    0 ≤ expense Λ r l a R ω := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem bill_le_expense (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) {i : ℤ}
    (hi : i ∈ marks R) (ω : Inputs) : |bill Λ r l (l.anchor a i) ω| ≤ expense Λ r l a R ω :=
  Finset.single_le_sum (f := fun k => |bill Λ r l (l.anchor a k) ω|) (fun _ _ => abs_nonneg _) hi

theorem expense_uses (h : Scale f n m) (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (R : ℕ) :
    Uses (region l a R) (expense Λ r l a R) := by
  intro ω η he
  refine Finset.sum_congr rfl fun i hi => congrArg abs ?_
  exact ((bill_uses h Λ r l _).mono ((box_mono h.drift.le (by decide : 101 ≤ 107)).trans
    (box_subset_region _ _ hi))) _ _ he

theorem expense_translate (Λ : ℕ) (r : Rule f) (l : Label f) (a b : Point) (R : ℕ) (ω : Inputs) :
    expense Λ r l (a+b) R ω = expense Λ r l a R (shift b ω) := by
  simp only [expense,l.anchor_shift,bill_translate]

theorem expense_reflect (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (R : ℕ) (ω : Inputs) :
    expense Λ r l.flip (mirror a) R (flip ω) = expense Λ r l a R ω := by
  simp only [expense,l.anchor_flip,bill_reflect]

def switchExpense (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (t : Label f) (b : Point)
    (R : ℕ) (ω : Inputs) :=
  ∑ i ∈ marks R, ∑ j ∈ marks R, switchCost Λ r l (l.anchor a i) t (t.anchor b j) ω

theorem switchExpense_small (hΛ : 0 < Λ) (h : Scale f n m) (hr : r.mean Λ ≤ β)
    (hl : l.road.mean Λ ≤ β) (ht : t.road.mean Λ ≤ β) (a b : Point) (R : ℕ) :
    Small Λ (switchExpense Λ r l a t b R) ((marks R).card*((marks R).card*(1085404*β))) := by
  unfold switchExpense
  apply Small.sum
  intro i _
  apply Small.sum
  exact fun _ _ => switch_small hΛ h hr hl ht _ _

theorem switchExpense_nonneg (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (t : Label f)
    (b : Point) (R : ℕ) (ω : Inputs) : 0 ≤ switchExpense Λ r l a t b R ω :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => switch_nonneg _ _ _ _ _ _ _

theorem switchExpense_uses (h : Scale f n m) (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point)
    (t : Label f) (b : Point) (R : ℕ) :
    Uses (region l a R) (switchExpense Λ r l a t b R) := by
  intro ω η he
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
  exact ((switch_uses h Λ r l _ t _).mono (box_subset_region _ _ hi)) _ _ he

theorem switchExpense_translate (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (t : Label f)
    (b c : Point) (R : ℕ) (ω : Inputs) :
    switchExpense Λ r l (a+c) t (b+c) R ω = switchExpense Λ r l a t b R (shift c ω) := by
  simp only [switchExpense,Label.anchor_shift,switch_translate]

theorem switchExpense_reflect (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (t : Label f)
    (b : Point) (R : ℕ) (ω : Inputs) :
    switchExpense Λ r l.flip (mirror a) t.flip (mirror b) R (flip ω) =
      switchExpense Λ r l a t b R ω := by
  simp only [switchExpense,Label.anchor_flip,switch_reflect]

theorem switchExpense_comm (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (t : Label f)
    (b : Point) (R : ℕ) (ω : Inputs) :
    switchExpense Λ r l a t b R ω = switchExpense Λ r t b l a R ω := by
  rw [switchExpense,switchExpense,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    switch_comm _ _ _ _ _ _ _

theorem le_double_sum {ι κ : Type*} {s : Finset ι} {t : Finset κ} (F : ι → κ → ℝ)
    (hp : ∀ i j, 0 ≤ F i j) {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ t) :
    F i j ≤ ∑ x ∈ s, ∑ y ∈ t, F x y :=
  (Finset.single_le_sum (f := F i) (fun _ _ => hp _ _) hj).trans
    (Finset.single_le_sum (f := fun x => ∑ y ∈ t, F x y)
      (fun _ _ => Finset.sum_nonneg fun _ _ => hp _ _) hi)

theorem switch_window (h : Scale f n m) (Λ : ℕ) (r : Rule f)
    (hl : Through ((l.route a).site ω) u) (ht : Through ((t.route b).site ω) u)
    (ha : InWindow f a R u) (hb : InWindow f b R u) :
    |localValue Λ r l a u ω-localValue Λ r t b u ω| ≤ switchExpense Λ r l a t b R ω := by
  have hf := layers_pos h
  exact (switch_le h Λ r (Label.visit_index hf hl) (Label.visit_index hf ht)).trans
    (le_double_sum (fun i j => switchCost Λ r l (l.anchor a i) t (t.anchor b j) ω)
      (fun _ _ => switch_nonneg _ _ _ _ _ _ _) (index_mem hf ha) (index_mem hf hb))

def variationExpense (Λ : ℕ) (r : Rule f) (l : Label f) (a : Point) (t : Label f) (b : Point)
    (R : ℕ) (ω : Inputs) :=
  ∑ i ∈ marks R, ∑ j ∈ marks R, |variation Λ r l (l.anchor a i) t (t.anchor b j) ω|

theorem variationExpense_small {D : ℕ} (hΛ : 0 < Λ) (h : Scale f n m) (hb : b ∈ box f a D)
    (hr : r.mean Λ ≤ β) (hl : l.road.mean Λ ≤ β) (ht : t.road.mean Λ ≤ β) (R : ℕ) :
    Small Λ (variationExpense Λ r l a t b R)
      ((marks R).card*((marks R).card*(((↑(R+D+R:ℕ)+1)*120600+241204)*β))) := by
  unfold variationExpense
  apply Small.sum
  intro i hi
  apply Small.sum
  intro j hj
  have h₁ := l.anchor_near h.drift.le a (mem_marks.mp hi)
  have h₂ := t.anchor_near h.drift.le b (mem_marks.mp hj)
  exact (variation_small hΛ h (box_add (box_add (box_symm h₁) hb) h₂) hr hl ht).abs

theorem variation_window (hΛ : 0 < Λ) (hf : 0 < f.layers) (r : Rule f)
    (l : Label f) (a : Point) (t : Label f) (b : Point) (R : ℕ) :
    ∀ᵐ ω ∂inputs Λ, ∀ u v, Through ((l.route a).site ω) u → Through ((t.route b).site ω) v →
      InWindow f a R u → InWindow f b R v →
      |(correction Λ u ω.1-localValue Λ r l a u ω)-
        (correction Λ v ω.1-localValue Λ r t b v ω)| ≤ variationExpense Λ r l a t b R ω := by
  have hm : ∀ᵐ ω ∂inputs Λ, ∀ i j u v, l.Visits (l.anchor a i) ω u →
      t.Visits (t.anchor b j) ω v →
      |(correction Λ u ω.1-GAt Λ r l (l.anchor a i) u ω)-
        (correction Λ v ω.1-GAt Λ r t (t.anchor b j) v ω)| ≤
        variation Λ r l (l.anchor a i) t (t.anchor b j) ω :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => variation_bound hΛ hf r l _ t _
  filter_upwards [hm] with ω hw u v hu hv ha hb
  exact ((hw _ _ _ _ (Label.visit_index hf hu) (Label.visit_index hf hv)).trans
    (le_abs_self _)).trans
    (le_double_sum (fun i j => |variation Λ r l (l.anchor a i) t (t.anchor b j) ω|)
      (fun _ _ => abs_nonneg _) (index_mem hf ha) (index_mem hf hb))

end
end KPZ.Local
