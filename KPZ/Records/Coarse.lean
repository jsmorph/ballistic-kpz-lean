module

public import KPZ.Records.Connector

@[expose] public section

namespace KPZ.Records

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

def MeshEstimate (b K p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → ∀ᶠ J : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
    ∀ k₀ L, Ready b K p k₀ k L → ∀ c : ℝ, ∀ᶠ B : Box in atTop,
      (grid 1 (5*L)).real {ω | ¬ MeshGood c b C k L J (slices ω B)} ≤ q

def coarseTest (c b R m ε : ℝ) (k i n : ℕ) (rs : List History) : Prop :=
  Fast (c+b*i) b ((R+10)*2^k) (-m) ((profile b-m*b)*n + ε*2^k/2) ((rs.drop i).take n)

def CoarseFast (c b R m ε : ℝ) (k L J : ℕ) (rs : List History) : Prop :=
  ∃ i n : ℕ, mesh L J ∣ i ∧ mesh L J ∣ n ∧ 0 < n ∧ i+n ≤ 5*L ∧ coarseTest c b R m ε k i n rs

def count (J : ℕ) := 20*16^J

def pairs (L J : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.range (count J)) ×ˢ (Finset.range (count J))).image
    fun p => (p.1 * mesh L J, p.2 * mesh L J)).filter fun p => 0 < p.2 ∧ p.1+p.2 ≤ 5*L

theorem card_pairs (L J : ℕ) : (pairs L J).card ≤ (count J)^2 := by
  unfold pairs
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product,Finset.card_range,pow_two]

variable {b K p : ℝ} {k₀ k L J i n : ℕ}

theorem Ready.mem_pairs (h : Ready b K p k₀ k L) (hj : J ≤ last k L)
    (hi : mesh L J ∣ i) (hn : mesh L J ∣ n) (hp : 0 < n) (ht : i+n ≤ 5*L) :
    (i,n) ∈ pairs L J := by
  have hc : 5*L < count J * mesh L J := by
    unfold count
    linarith [h.mesh_lower hj]
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hn
  rw [Nat.mul_comm] at hx hy
  have hx' : x < count J := by
    apply lt_of_not_ge
    intro hq
    have hh := Nat.mul_le_mul_right (mesh L J) hq
    omega
  have hy' : y < count J := by
    apply lt_of_not_ge
    intro hq
    have hh := Nat.mul_le_mul_right (mesh L J) hq
    omega
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hx',Finset.mem_range.mpr hy'⟩,Prod.ext hx.symm hy.symm⟩,hp,ht⟩

end
end KPZ.Records
