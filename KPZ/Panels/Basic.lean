module

public import KPZ.Lower.Speed

@[expose] public section

namespace KPZ.Panels

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road Local Junction

def layer (c : Setup) (i : ℕ) : ℤ := (i:ℤ)*c.f.layers

def tileAt (c : Setup) (X : ℤ → ℤ) (t : ℤ) := c.tile (.site t (X t))

def atRow (c : Setup) (X : ℤ → ℤ) (i : ℕ) := X (layer c i) / c.f.drift

def sample (c : Setup) (X : ℤ → ℤ) (i : ℕ) : Point := (i,atRow c X i)

def steps (X : ℤ → ℤ) := ∀ t, |X (t+1)-X t| ≤ 1

def payment (c : Setup) (X : ℤ → ℤ) (N : ℕ) (ω : Inputs) :=
  Road.travel c.Λ ω.1 X 0 (N*c.f.layers) / c.β

def segment (c : Setup) (X : ℤ → ℤ) (a b : ℕ) :=
  (Finset.Icc (layer c a) (layer c b)).image (tileAt c X)

def thick (d : ℕ) (S : Finset Point) := S.biUnion fun x => Lattice.ball x d

def cells (c : Setup) (X : ℤ → ℤ) (N d : ℕ) := thick d (segment c X 0 N)

def movement (c : Setup) (X : ℤ → ℤ) (N T : ℕ) :=
  ∑ i ∈ Finset.range (N/T), |(atRow c X ((i+1)*T):ℝ)-atRow c X (i*T)|

def speedGap (M : ℝ) (x y : Point) := |(y.2:ℝ)-x.2| - M*|(y.1:ℝ)-x.1|

def excess (M : ℝ) (S : Finset Point) :=
  (insert 0 ((S ×ˢ S).image fun p => speedGap M p.1 p.2)).sup'
    (Finset.insert_nonempty _ _) id

def totalExcess (c : Setup) (X : ℤ → ℤ) (M : ℝ) (N m : ℕ) :=
  ∑ i ∈ Finset.range (N/m+1), excess M (segment c X (i*m) (min ((i+1)*m) N))

variable {c : Setup} {X : ℤ → ℤ} {i j a b N T d : ℕ} {S : Finset Point} {x y : Point} {M : ℝ}

theorem tile_sample (c : Setup) (X : ℤ → ℤ) (i : ℕ) :
    tileAt c X (layer c i) = sample c X i :=
  Prod.ext (c.row_site _ _) rfl

theorem layer_mono (c : Setup) : StrictMono (layer c) := by
  intro i j h
  exact mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr h) (by exact_mod_cast c.layers)

theorem sample_mem (hi : a ≤ i) (hj : i ≤ b) : sample c X i ∈ segment c X a b :=
  Finset.mem_image.mpr ⟨_,Finset.mem_Icc.mpr ⟨(layer_mono c).monotone hi,
    (layer_mono c).monotone hj⟩,tile_sample c X i⟩

theorem segment_mono (hi : i ≤ a) (hj : b ≤ j) :
    segment c X a b ⊆ segment c X i j :=
  Finset.image_subset_image (Finset.Icc_subset_Icc ((layer_mono c).monotone hi)
    ((layer_mono c).monotone hj))

theorem mem_thick : y ∈ thick d S ↔ ∃ x ∈ S, Lattice.distance x y ≤ d := by
  simp only [thick,Finset.mem_biUnion,mem_ball]

theorem segment_rows (hx : x ∈ segment c X a b) : (a:ℤ) ≤ x.1 ∧ x.1 ≤ (b:ℤ) := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp ht
  have h (t : ℤ) : (tileAt c X t).1 = c.row (.site t (X t)) := rfl
  have hm : Monotone (fun t => (tileAt c X t).1) := by
    intro p q hpq
    dsimp only
    rw [h,h]
    exact c.row_mono (by simp only [Vertex.height]; omega)
  simpa only [tile_sample,sample] using And.intro (hm hl) (hm hu)

theorem excess_nonneg (M : ℝ) (S : Finset Point) : 0 ≤ excess M S :=
  Finset.le_sup' id (Finset.mem_insert_self _ _)

theorem gap_le (M : ℝ) (hx : x ∈ S) (hy : y ∈ S) : speedGap M x y ≤ excess M S :=
  Finset.le_sup' id (show speedGap M x y ∈
    insert 0 ((S ×ˢ S).image fun p => speedGap M p.1 p.2) from
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩))

theorem excess_le {v : ℝ} (hv : 0 ≤ v) (h : ∀ x ∈ S, ∀ y ∈ S, speedGap M x y ≤ v) :
    excess M S ≤ v := by
  apply (Finset.sup'_le_iff _ _).mpr
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl|hr
  · exact hv
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hr
  exact h _ (Finset.mem_product.mp hxy).1 _ (Finset.mem_product.mp hxy).2

def tourLength (S : Finset Point) := sInf {L | Lattice.Tour 0 L S}

theorem tourLength_spec (S : Finset Point) : Lattice.Tour 0 (tourLength S) S := by
  have h : {L | Lattice.Tour 0 L S}.Nonempty := by
    refine ⟨Lattice.length 0 S.toList,?_⟩
    simpa only [Set.mem_ofPred_eq,Finset.toList_toFinset] using Lattice.tour_list 0 S.toList
  exact Nat.sInf_mem h

def trace (c : Setup) (X : ℤ → ℤ) (N d : ℕ) :=
  (Lower.as_list (tourLength_spec (cells c X N d))).choose

theorem trace_eq (c : Setup) (X : ℤ → ℤ) (N d : ℕ) :
    (trace c X N d).toFinset = cells c X N d :=
  (Lower.as_list (tourLength_spec (cells c X N d))).choose_spec.1

theorem trace_valid {L : ℕ} (h : Lattice.Tour 0 L (cells c X N d)) :
    Lattice.Valid 0 L 1 (trace c X N d) := by
  have hu : tourLength (cells c X N d) ≤ L :=
    Nat.sInf_le (s := {l | Lattice.Tour 0 l (cells c X N d)}) h
  obtain ⟨hn,hc⟩ := (Lower.as_list (tourLength_spec (cells c X N d))).choose_spec.2
  exact ⟨hc.trans hu,List.nodup_iff_count_le_one.mp hn⟩

end
end KPZ.Panels
