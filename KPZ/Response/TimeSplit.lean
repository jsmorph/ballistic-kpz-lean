module

public import KPZ.Response.SplitReads

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Rings

variable {x y z : Input} {f : ℕ → Input} {n m : ℕ}

private theorem row_limit (h : Tendsto f atTop (𝓝 y)) (i : Tile) (n : ℕ) :
    ∀ᶠ k in atTop, f k i n = y i n := by
  have he := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) n
  rw [nhds_discrete,tendsto_pure] at he
  exact he

private theorem regular_limit (hx : Regular x) (hy : y ≤ x) (h : Tendsto f atTop (𝓝 y))
    (he : ∀ k, Regular (f k)) : Regular y := by
  constructor
  · intro n i
    obtain ⟨k,h₁,h₂⟩ := ((row_limit h i n).and (row_limit h i (n+1))).exists
    rw [← h₁,← h₂,(he k).merge n i]
  · intro m B
    filter_upwards [hx.sparse m B] with n hn j
    exact (hn j).of_le fun i => hy (m,i) n j

private def Stable (P : ℝ → ℝ → Prop) : Prop :=
  ∀ ⦃a b c d⦄, a ≤ b → c ≤ d → P a d → P b c

private def Fixed (P : ℝ → ℝ → Prop) (x y : Input) (n : ℕ) :=
  ∀ (i : Tile) (j : Fin (2^n)),
    P (date i.1 n j) (date i.1 n (j.val+1)) → y i n j = x i n j

variable {P : ℝ → ℝ → Prop}

private theorem fixed_prev (hp : Stable P) (hx : Regular x) (hy : Regular y)
    (he : Fixed P x y (n+1)) : Fixed P x y n := by
  intro i j hj
  have ha : date i.1 (n+1) (left j) = date i.1 n j := date_coarse _ _ _
  have hb : date i.1 (n+1) ((right j).val+1) = date i.1 n (j.val+1) := by
    simp only [right,show 2*j.val+1+1 = 2*(j.val+1) by omega,date_coarse]
  have hc := (date_mono i.1 (n+1)).monotone
  have h₁ : date i.1 (n+1) ((left j).val+1) ≤ date i.1 n (j.val+1) := by
    rw [← hb]
    exact hc (by simp [left,right])
  have h₂ : date i.1 n j ≤ date i.1 (n+1) (right j) := by
    rw [← ha]
    exact hc (by simp [left,right])
  rw [hx.merge n i,hy.merge n i,merge,merge,he i _ (hp ha.ge h₁ hj),he i _ (hp h₂ hb.le hj)]

private theorem fixed_limit {φ : ℕ → ℕ} (hp : Stable P) (hx : Regular x)
    (h : Tendsto f atTop (𝓝 y)) (he : ∀ k, Regular (f k)) (hφ : StrictMono φ)
    (hf : ∀ k, Fixed P x (f k) (φ k)) (n : ℕ) : Fixed P x y n := by
  intro i j hj
  obtain ⟨k,hk,h₁⟩ := ((hφ.tendsto_atTop.eventually_ge_atTop n).and (row_limit h i n)).exists
  have hu (m : ℕ) (hm : n ≤ m) (hh : Fixed P x (f k) m) : Fixed P x (f k) n := by
    induction hm with
    | refl => exact hh
    | step _ ih => exact ih (fixed_prev hp hx (he k) hh)
  rw [← h₁]
  exact hu _ hk (hf k) i j hj

private theorem read_eq (hp : Stable P) (hx : Regular x) (hy : Regular y)
    (hf : ∀ n, Fixed P x y n) {s t : ℝ} (h : P s t) : read y s t = read x s t := by
  funext B
  rw [read,read]
  split
  · unfold sequence
    congr 2
    funext j
    let m := ⌊s⌋ + (j.val:ℤ)
    obtain ⟨n,h₁,h₂⟩ := ((hx.stabilizes s t m B).and (hy.stabilizes s t m B)).exists
    change unit y s t m B = unit x s t m B
    rw [← h₁,← h₂,approximation,approximation]
    congr 2
    funext k
    rw [piece,piece]
    split
    next he =>
      congr 1
      exact funext fun i => hf n (m,i.val) k (hp he.1 he.2 h)
    rfl
  rfl

/-- An exact split of the counts at any real time.  Each side preserves
every read wholly on that side, simultaneously. -/
theorem split_time (hx : Regular x) (u : ℝ) :
    ∃ y z, Regular y ∧ Regular z ∧ y+z = x ∧
      (∀ s t, t ≤ u → read y s t = read x s t) ∧
      ∀ s t, u ≤ s → read z s t = read x s t := by
  let P := fun (_ t : ℝ) => t ≤ u
  let Q := fun (s _ : ℝ) => u ≤ s
  have hp : Stable P := fun _ _ _ _ _ he h => he.trans h
  have hq : Stable Q := fun _ _ _ _ he _ h => le_trans h he
  let T := fun n => {a : Index n | date a.1 n (a.2.val+1) ≤ u}
  choose y z hy hz he h₁ h₂ using fun n => retain_pair hx (T n)
  have hf (n) : Fixed P x (y n) n := by
    intro i j h
    have ht : (i.1,j) ∈ T n := h
    simpa only [level,retain,ite_eq_left ht] using congrFun (congrFun (h₁ n) i) j
  have hg (n) : Fixed Q x (z n) n := by
    intro i j h
    have ht : (i.1,j) ∈ (T n)ᶜ :=
      (lt_of_le_of_lt h (bins_positive n (i.1,j))).not_ge
    simpa only [level,retain,ite_eq_left ht] using congrFun (congrFun (h₂ n) i) j
  have hh (n) : (y n,z n) ∈ Set.Icc (0,0) (x,x) :=
    ⟨⟨zero_le,zero_le⟩,⟨(le_add_of_nonneg_right zero_le).trans_eq (he n),
      (le_add_of_nonneg_left zero_le).trans_eq (he n)⟩⟩
  obtain ⟨⟨a,b⟩,hab,φ,hφ,h⟩ := isCompact_Icc.tendsto_subseq hh
  have h₃ : Tendsto (y ∘ φ) atTop (𝓝 a) := h.fst_nhds
  have h₄ : Tendsto (z ∘ φ) atTop (𝓝 b) := h.snd_nhds
  have ha : Regular a := regular_limit hx hab.2.1 h₃ (fun _ => hy _)
  have hb : Regular b := regular_limit hx hab.2.2 h₄ (fun _ => hz _)
  refine ⟨a,b,ha,hb,?_,fun _ _ h => read_eq hp hx ha
      (fixed_limit hp hx h₃ (fun _ => hy _) hφ (fun _ => hf _)) h,
    fun _ _ h => read_eq hq hx hb (fixed_limit hq hx h₄ (fun _ => hz _) hφ (fun _ => hg _)) h⟩
  exact tendsto_nhds_unique_of_eventuallyEq (h₃.add h₄) tendsto_const_nhds
    (Eventually.of_forall fun _ => he _)

end Rings

end Coordinates

end Response

end
end KPZ
