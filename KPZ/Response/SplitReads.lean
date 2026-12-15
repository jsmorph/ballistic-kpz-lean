module

public import KPZ.Response.MeshRead

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Rings

open scoped Classical

variable {n : ℕ} {x y : Input} {s t : ℝ} {T U : Set (Index n)}

def active (s t : ℝ) (p : Index n) : Prop :=
  s ≤ date p.1 n p.2 ∧ date p.1 n (p.2.val+1) ≤ t

def retain (x : Input) (T : Set (Index n)) (i : Tile) : Row n := fun j =>
  if (i.1,j) ∈ T then x i n j else 0

theorem retain_pair (hx : Regular x) (T : Set (Index n)) :
    ∃ y z, Regular y ∧ Regular z ∧ y+z = x ∧ level n y = retain x T ∧
      level n z = retain x Tᶜ := by
  have h : retain x T ≤ level n x := by
    intro i j
    unfold retain level
    split <;> simp
  obtain ⟨y,z,hy,hz,he,hf⟩ := split hx h
  refine ⟨y,z,hy,hz,he,hf,?_⟩
  funext i j
  have h₁ : y i n j + z i n j = x i n j := congrArg (fun u : Input => u i n j) he
  have h₂ : y i n j = retain x T i j := congrFun (congrFun hf i) j
  by_cases hp : (i.1,j) ∈ T
  all_goals simp [retain,level,hp] at h₂ ⊢; omega

private theorem retained (hy : level n y = retain x T)
    (h : ∀ p, active s t p → (p ∈ T ↔ p ∈ U)) (B : Box) :
    letters y s t B n = selected (letters x s t B n) U := by
  funext p
  by_cases hh : active s t p
  · have he (i : B) : y (p.1,i.val) n p.2 = if p ∈ U then x (p.1,i.val) n p.2 else 0 := by
      have ht := congrFun (congrFun hy (p.1,i.val)) p.2
      simpa only [level,retain,Prod.mk.eta,h p hh] using ht
    by_cases hu : p ∈ U
    all_goals simp [letters,piece,selected,atom,show s ≤ date p.1 n p.2 from hh.1,
      show date p.1 n (p.2.val+1) ≤ t from hh.2,he,hu]
  simp [letters,piece,selected,show ¬(s ≤ date p.1 n p.2 ∧ date p.1 n (p.2.val+1) ≤ t) from hh]

variable {ι : Type} {q : ι → Interval} {B : ι → Box} {r w : ι → History}

private theorem active_unique (hd : Separated q) {i j : ι} {p : Index n}
    (hi : active (q i).1 (q i).2 p) (hj : active (q j).1 (q j).2 p) : i = j := by
  by_contra h
  have ht : date p.1 n p.2 < date p.1 n (p.2.val+1) := bins_positive n p
  rcases hd h with h|h
  · exact ht.not_ge (hi.2.trans (h.trans hj.1))
  exact ht.not_ge (hj.2.trans (h.trans hi.1))

/-- Disjoint choices of letters on finitely many nonoverlapping intervals
lift to a common split of the clock counts. -/
theorem split_reads [Finite ι] (hx : Regular x) (ht : ∀ i, (q i).1 ≤ (q i).2)
    (hd : Separated q) (h : ∀ i, Separate (read x (q i).1 (q i).2 (B i)) (r i) (w i)) :
    ∃ y z, Regular y ∧ Regular z ∧ y+z = x ∧ ∀ i,
      (r i).Sublist (read y (q i).1 (q i).2 (B i)) ∧
      (w i).Sublist (read z (q i).1 (q i).2 (B i)) := by
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun i => read_mesh hx (ht i) (B i)).exists
  have he (i) : Separate ((mesh (q i).1 (q i).2 n).flatMap
      (letters x (q i).1 (q i).2 (B i) n)) (r i) (w i) := by
    rw [(hn i).1]
    exact h i
  choose S _ hu hv using fun i => (he i).allocate (mesh_nodup _ _ _) (letters_short _ _ _ _ _)
  let T : Set (Index n) := {p | ∃ i, active (q i).1 (q i).2 p ∧ p ∈ S i}
  have hT (i : ι) (p) (hp : active (q i).1 (q i).2 p) : p ∈ T ↔ p ∈ S i := by
    refine ⟨?_,fun h => ⟨i,hp,h⟩⟩
    rintro ⟨j,hj,he⟩
    rwa [active_unique hd hp hj]
  obtain ⟨y,z,hy,hz,hx',hy',hz'⟩ := retain_pair hx T
  have hyx : y ≤ x := by rw [← hx']; exact le_add_of_nonneg_right zero_le
  have hzx : z ≤ x := by rw [← hx']; exact le_add_of_nonneg_left zero_le
  refine ⟨y,z,hy,hz,hx',fun i => ⟨?_,?_⟩⟩
  · refine List.Sublist.trans ?_ ((hn i).2 y hy hyx)
    rw [retained hy' (hT i)]
    exact hu i
  · refine List.Sublist.trans ?_ ((hn i).2 z hz hzx)
    have hc (p) (hp : active (q i).1 (q i).2 p) : p ∈ Tᶜ ↔ p ∈ (S i)ᶜ := not_congr (hT i p hp)
    rw [retained hz' hc]
    exact hv i

theorem split_read {x : Input} {s t : ℝ} {B : Box} {r w : History}
    (hx : Regular x) (ht : s ≤ t) (h : Separate (read x s t B) r w) :
    ∃ y z, Regular y ∧ Regular z ∧ y+z = x ∧ r.Sublist (read y s t B) ∧
      w.Sublist (read z s t B) := by
  have hd : Separated (fun _ : Unit => (s,t)) :=
    fun _ _ he => (he (Subsingleton.elim _ _)).elim
  obtain ⟨y,z,hy,hz,he,hh⟩ := split_reads (B := fun _ => B) (r := fun _ => r)
    (w := fun _ => w) hx (fun _ => ht) hd (fun _ => h)
  exact ⟨y,z,hy,hz,he,hh ()⟩

end Rings

end Coordinates

end Response

end
end KPZ
