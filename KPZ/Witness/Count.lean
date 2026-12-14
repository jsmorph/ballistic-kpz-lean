module

public import KPZ.Witness.Ordered
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

abbrev Label := ℤ × ℤ

def Near (x y : Label) : Prop := |y.1-x.1| ≤ 3 ∧ |y.2-x.2| ≤ 3

def neighbors (x : Label) : Finset Label :=
  Finset.Icc (x.1-3) (x.1+3) ×ˢ Finset.Icc (x.2-3) (x.2+3)

theorem mem_neighbors {x y : Label} : y ∈ neighbors x ↔ Near x y := by
  simp only [neighbors,Near,Finset.mem_product,Finset.mem_Icc,abs_le]
  omega

theorem neighbors_card (x : Label) : (neighbors x).card = 49 := by
  rw [neighbors,Finset.card_product,Int.card_Icc,Int.card_Icc]
  rw [show (x.1+3+1-(x.1-3)).toNat = 7 by omega,show (x.2+3+1-(x.2-3)).toNat = 7 by omega]

def itineraries (x : Label) : ℕ → Finset (List Label)
  | 0 => {[x]}
  | N+1 => (neighbors x).biUnion fun y => (itineraries y N).image (List.cons x)

theorem mem_itineraries {x : Label} {N : ℕ} {l : List Label} :
    l ∈ itineraries x N ↔ l.length = N+1 ∧ l.head? = some x ∧ l.IsChain Near := by
  induction N generalizing x l with
  | zero =>
    cases l with
    | nil => simp [itineraries]
    | cons z l =>
      cases l <;> simp [itineraries]
  | succ n ih =>
    rw [itineraries,Finset.mem_biUnion]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hl,he,hchain⟩ := ih.mp hp
      exact ⟨by simp [hl],rfl,List.isChain_cons.mpr
        ⟨by simpa [he] using mem_neighbors.mp hy,hchain⟩⟩
    · rintro ⟨hl,he,hchain⟩
      match l with
      | [] => contradiction
      | [z] => simp at hl
      | z :: y :: u =>
        have hz : z = x := Option.some.inj he
        subst z
        obtain ⟨hn,hc⟩ := List.isChain_cons_cons.mp hchain
        refine ⟨y,mem_neighbors.mpr hn,Finset.mem_image.mpr ⟨y::u,ih.mpr ⟨?_,rfl,hc⟩,rfl⟩⟩
        exact Nat.succ.inj hl

theorem itineraries_card (x : Label) (N : ℕ) : (itineraries x N).card ≤ 49^N := by
  induction N generalizing x with
  | zero => simp [itineraries]
  | succ n ih =>
    rw [itineraries,pow_succ']
    nth_rw 1 [← neighbors_card x]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun y _ => Finset.card_image_le.trans (ih y)

def readCounts : List Bool → List ℕ
  | [] => [0]
  | false :: w => 0 :: readCounts w
  | true :: w => match readCounts w with
    | [] => []
    | k :: l => (k+1) :: l

private theorem unpack_run (k : ℕ) {l : List ℕ} {w : List Bool} (h : readCounts w = 0 :: l) :
    readCounts (List.replicate k true ++ w) = k :: l := by
  induction k with
  | zero => exact h
  | succ n ih => simp [List.replicate_succ,readCounts,ih]

private theorem unpack_exists (k : ℕ) (l : List ℕ) :
    ∃ w : List Bool, w.length = (k+l.sum) + l.length ∧ readCounts w = k :: l := by
  induction l generalizing k with
  | nil => exact ⟨_,by simp,unpack_run k (w := []) rfl⟩
  | cons x l ih =>
    obtain ⟨w,hw,he⟩ := ih x
    refine ⟨_,?_,unpack_run k (w := false::w) (by simp [readCounts,he])⟩
    simp only [List.length_append,List.length_replicate,List.length_cons,List.sum_cons]
    omega

def assignments (N d : ℕ) : Finset (List ℕ) :=
  ((Finset.univ : Finset (Fin (d+N) → Bool)).image fun v => readCounts (List.ofFn v)).filter
    fun l => l.length = N+1 ∧ l.sum = d

theorem mem_assignments {N d : ℕ} {l : List ℕ} :
    l ∈ assignments N d ↔ l.length = N+1 ∧ l.sum = d := by
  rw [assignments,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rcases l with _|⟨k,l⟩
  · simp at h
  obtain ⟨w,hw,he⟩ := unpack_exists k l
  have he' : w.length = d+N := by
    simp only [List.length_cons,List.sum_cons] at h
    omega
  rw [← he']
  exact Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,by simpa using he⟩

theorem assignments_card {N d : ℕ} (hd : d ≤ N) : (assignments N d).card ≤ 4^N := by
  apply (Finset.card_filter_le _ _).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  calc
    _ ≤ 2^(N+N) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hd _)
    _ = _ := by rw [← Nat.two_mul,pow_mul]; rfl

end
end KPZ.Witness
