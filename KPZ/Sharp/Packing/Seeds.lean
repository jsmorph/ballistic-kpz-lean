module

public import KPZ.Sharp.Packing.Coins

@[expose] public section

namespace KPZ.Sharp.Packing

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Penalty Road ProbabilityTheory

def stream (f : ℕ → ℕ) (y : Labels) : Labels := fun p n => y p (f n)

theorem stream_law {f : ℕ → ℕ} (h : Function.Injective f) :
    MeasurePreserving (stream f) labels labels := by
  refine ⟨by unfold stream; fun_prop,?_⟩
  let μ := Measure.infinitePi (fun _ : ℕ => uniform)
  have he : μ.map (fun y n => y (f n)) = μ := Measure.map_infinitePi_infinitePi_of_inj h
  have hm := Measure.infinitePi_map_pi (fun _ : Point => μ)
    (f := fun _ y n => y (f n)) (fun _ => by fun_prop)
  simp only [he] at hm
  exact hm

def indices (f : ℕ → ℕ) := {p : Point × ℕ | p.2 ∈ Set.range f}

def extract (f : ℕ → ℕ) (q : indices f → ℝ) : Labels :=
  fun p n => q ⟨(p,f n),n,rfl⟩

theorem stream_independent {f h : ℕ → ℕ} (he : ∀ i j, f i ≠ h j) :
    IndepFun (stream f) (stream h) labels := by
  have hd : Disjoint (indices f) (indices h) := by
    apply Set.disjoint_left.mpr
    rintro p ⟨i,hi⟩ ⟨j,hj⟩
    exact he i j (hi.trans hj.symm)
  have hh := labels_independent.indepFun_set _ _ hd (fun _ => by fun_prop)
  have hm (f) : Measurable (extract f) := by unfold extract; fun_prop
  exact hh.comp (hm f) (hm h)

def split (Λ : ℕ) (y : Labels) : Inputs := (toss Λ y,stream Nat.succ y)

theorem split_law (Λ : ℕ) : MeasurePreserving (split Λ) labels (inputs Λ) := by
  have hl := toss_law Λ
  have hr := stream_law Nat.succ_injective
  have hi : IndepFun (toss Λ) (stream Nat.succ) labels :=
    (stream_independent (f := fun _ => 0) (h := Nat.succ) (by simp)).comp
      hl.measurable measurable_id
  refine ⟨hl.measurable.prodMk hr.measurable,?_⟩
  exact (hi.map_prod_eq_prod_map_map hl.measurable.aemeasurable hr.measurable.aemeasurable).trans
    (by rw [hl.map_eq,hr.map_eq]; rfl)

def side (s : Bool) (n : ℕ) := 2*n+s.toNat

def fresh (Λ : ℕ) (s : Bool) := split Λ ∘ stream (side s)

theorem fresh_law (Λ : ℕ) (s : Bool) : MeasurePreserving (fresh Λ s) labels (inputs Λ) :=
  (split_law Λ).comp (stream_law (by intro i j he; unfold side at he; omega))

theorem fresh_independent (Λ : ℕ) : IndepFun (fresh Λ false) (fresh Λ true) labels := by
  have hi : IndepFun (stream (side false)) (stream (side true)) labels :=
    stream_independent (by intro i j; simp only [side,Bool.toNat_false,Bool.toNat_true]; omega)
  exact hi.comp (split_law Λ).measurable (split_law Λ).measurable

end
end KPZ.Sharp.Packing
