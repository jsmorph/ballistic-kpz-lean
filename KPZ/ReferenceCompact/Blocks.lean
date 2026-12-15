module

public import KPZ.ReferenceCompact.Support

@[expose] public section

namespace KPZ.ReferenceCompact

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference ReferenceSpatial ReferenceShape Set Comparison.Endpoint
open Response (walk)

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y A B C D K M R : ℝ}
  {z z' : Environment}
variable {α β : Rate} {w : State}
variable {X : ℝ}
variable {a₀ a₁ b₀ b₁ i₀ i₁ j₀ j₁ : ℤ}
open Interpolation
variable {v₀ v₁ : Vertex}
open KPZDirectedLandscape
open scoped Intrinsic
open Intrinsic (Passage)
open KPZDirectedLandscape.FieldProbability
variable {Q : FieldLaw} {L : Set R4up} {δ ε : ℝ} {κ : ℕ → ℕ} {F : Passage}
variable {ι : Type*} {ℓ : Filter ι} {N : ι → ℕ} {Z : ι → Environment}
  {qx : R4up} {V : ι → Vertex} {t₀ t₁ t₂ : ℝ}
variable {γ : ProbabilityMeasure Draw}
open Geodesics
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
  {S : I → Set ℤ} {s₀ t₃ : I → ℝ}

theorem blocks_independent (h : Pairwise fun i j => Disjoint (S i) (S j)) :
    iIndepFun (β := fun i => S i → Row)
      (fun i (z : Environment) (j : S i) => z j.val) field := by
  let μ := iid (expMeasure 1)
  let p (a : Σ i, S i) : ℤ := a.2.val
  have hp : Function.Injective p := by
    rintro ⟨i,a,ha⟩ ⟨j,b,hb⟩ he
    change a = b at he
    subst b
    by_cases hij : i = j
    · subst j
      rfl
    exact (Set.disjoint_left.mp (h hij) ha hb).elim
  let g (z : Environment) (a : Σ i, S i) := z (p a)
  have hg : Measurable g := by unfold g;fun_prop
  have h₁ : field.map g = Measure.infinitePi (fun _ : Σ i, S i => μ) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => μ) hp
  have h₂ (i : I) : field.map (fun z (j : S i) => z j.val) =
      Measure.infinitePi (fun _ : S i => μ) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => μ) Subtype.val_injective
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (Measurable.of_eval fun x : S i =>
    measurable_pi_apply x.val).aemeasurable)]
  simp_rw [h₂]
  have he := Measure.infinitePi_map_piCurry (fun i (_ : S i) => μ)
  rw [← h₁,Measure.map_map (MeasurableEquiv.piCurry _).measurable hg,Measure.infinitePi_eq_pi] at he
  exact he

def padded (U : Set ℤ) (z : U → Row) : Environment := by
  classical
  exact fun i => if hi : i ∈ U then z ⟨i,hi⟩ else 0

theorem measurable_padded (U : Set ℤ) : Measurable (padded U) := by
  apply Measurable.of_eval
  intro i
  unfold padded
  split_ifs
  · exact measurable_pi_apply _
  exact measurable_const

theorem point_congr (i j : ℤ) (h : ∀ k : ℕ, k < m → z k = z' k) :
    Reference.point z i m j = Reference.point z' i m j := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    have he (l : ℤ) := ih l (fun k hk => h k (by omega))
    simp only [Reference.point,he,h m (by omega)]

def rows (n : ℕ) (s t : ℝ) : Set ℤ := Ico (2*coord n s) (2*coord n t)

theorem coord_mono (n : ℕ) {s t : ℝ} (h : s ≤ t) : coord n s ≤ coord n t :=
  Int.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))

omit [Fintype I] in
theorem rows_disjoint (n : ℕ) (hs : ∀ i, s₀ i < t₃ i)
    (hd : Pairwise (fun i j => Disjoint (Ioo (s₀ i) (t₃ i)) (Ioo (s₀ j) (t₃ j)))) :
    Pairwise (fun i j => Disjoint (rows n (s₀ i) (t₃ i)) (rows n (s₀ j) (t₃ j))) := by
  intro i j hij
  have h := hd hij
  dsimp only at h
  rw [Set.Ioo_disjoint_Ioo,min_le_iff,le_max_iff,le_max_iff] at h
  apply Set.disjoint_left.mpr
  rintro t ⟨ha,hb⟩ ⟨hc,he⟩
  rcases h with h|h
  · have := coord_mono n (h.resolve_left (hs i).not_ge)
    omega
  have := coord_mono n (h.resolve_right (hs j).not_ge)
  omega

theorem scaled_rows (n : ℕ) {s t : ℝ} (q : SlabPoints s t) (z : Environment) :
    scaled n (rounded n q.val) (padded (rows n s t) (fun j => z j.val)) =
      scaled n (rounded n q.val) z := by
  have ha := coord_mono n q.property.1
  have hb := coord_mono n q.property.2
  simp only [scaled,value,arc,rounded]
  congr 1
  apply point_congr
  intro k hk
  have hi : 2*coord n q.val.val.2.1 + k ∈ rows n s t := by
    rw [rows,mem_Ico]
    unfold span at hk
    omega
  unfold advance padded
  rw [dite_eq_left hi]

end
end KPZ.ReferenceCompact
