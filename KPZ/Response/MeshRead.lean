module

public import KPZ.Response.SeparateWords

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Rings

abbrev Index (n : ℕ) := ℤ × Fin (2^n)

def mesh (s t : ℝ) (n : ℕ) : List (Index n) :=
  (List.ofFn fun i : Fin (⌈t⌉-⌊s⌋).toNat => List.ofFn fun j => (⌊s⌋+i.val,j)).flatten

def letters (x : Input) (s t : ℝ) (B : Box) (n : ℕ) (a : Index n) : History :=
  piece x s t a.1 B n a.2

theorem mesh_nodup (s t : ℝ) (n : ℕ) : (mesh s t n).Nodup := by
  rw [mesh,List.nodup_flatten]
  constructor
  · intro l hl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact List.nodup_ofFn.mpr (fun _ _ he => congrArg Prod.snd he)
  rw [List.pairwise_ofFn]
  intro i j hij p hi hj
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hi
  obtain ⟨b,hb⟩ := List.mem_ofFn.mp hj
  have hh := congrArg Prod.fst hb
  dsimp only at hh
  omega

theorem letters_short (x : Input) (s t : ℝ) (B : Box) (n : ℕ) (a : Index n) :
    (letters x s t B n a).length ≤ 1 := by
  unfold letters piece atom
  split_ifs <;> simp

theorem mesh_eq (x : Input) (s t : ℝ) (B : Box) (n : ℕ) :
    (mesh s t n).flatMap (letters x s t B n) =
      (List.ofFn fun i : Fin (⌈t⌉-⌊s⌋).toNat =>
        approximation x s t (⌊s⌋+i.val) B n).flatten := by
  rw [mesh,List.flatMap_def,List.map_flatten,List.flatten_flatten,List.map_ofFn,List.map_ofFn]
  congr 2
  funext i
  rw [Function.comp_apply,Function.comp_apply,List.map_ofFn]
  rfl

variable {x : Input} {s t : ℝ}

private theorem smaller (hx : Regular x) (s t : ℝ) (B : Box) (m : ℤ) :
    ∀ᶠ n in atTop, ∀ y : Input, Regular y → y ≤ x →
      (approximation y s t m B n).Sublist (unit y s t m B) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.sparse m B)
  filter_upwards [eventually_ge_atTop N] with n hn y hy he
  obtain ⟨k,hk,hh⟩ := ((eventually_ge_atTop n).and (hy.stabilizes s t m B)).exists
  rw [← hh]
  clear hh
  induction hk with
  | refl => exact List.Sublist.refl _
  | @step j hj ih =>
    exact ih.trans (hy.refine_sublist s t fun i =>
      (hN j (hn.trans hj) i).of_le (fun a => he (m,a.val) j i))

theorem read_mesh (hx : Regular x) (hst : s ≤ t) (B : Box) :
    ∀ᶠ n in atTop, (mesh s t n).flatMap (letters x s t B n) = read x s t B ∧
      ∀ y : Input, Regular y → y ≤ x →
        ((mesh s t n).flatMap (letters y s t B n)).Sublist (read y s t B) := by
  have hh (i : Fin (⌈t⌉-⌊s⌋).toNat) :=
    (hx.stabilizes s t (⌊s⌋+i.val) B).and (smaller hx s t B (⌊s⌋+i.val))
  filter_upwards [eventually_all.mpr hh] with n hn
  constructor
  · rw [mesh_eq,read,ite_eq_left hst,sequence]
    exact congrArg (fun f => (List.ofFn f).flatten) (funext fun i => (hn i).1)
  · intro y hy h
    rw [mesh_eq,read,ite_eq_left hst,sequence]
    exact flatten_sublist fun i => (hn i).2 y hy h

end Rings

end Coordinates

end Response

end
end KPZ
