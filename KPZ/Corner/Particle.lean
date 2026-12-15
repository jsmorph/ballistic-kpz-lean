module

public import KPZ.Corner.Basic
public import KPZDirectedLandscape.TASEP.Generator.Derivative
import KPZDirectedLandscape.TASEP.Generator.Rates2
import KPZDirectedLandscape.TASEP.Law.Mass

@[expose] public section

namespace KPZ.Corner

open MeasureTheory ProbabilityTheory Filter Topology
open KPZDirectedLandscape.TASEP
open scoped NNReal ENNReal
noncomputable section

def particleEvent (N : ℕ) (D : Shape) : Set (Config N) :=
  {z | ∀ x ∈ D, ∀ i : Fin N, i.val = x.2 → x.1 ≤ z.val i + (i.val : ℤ)}

variable {N : ℕ} {u : ℕ → ℤ} {y z : Config N} {D : Shape} {x w : Cell}

def particleProb (y : Config N) (D : Shape) (t : ℝ) : ℝ :=
  (law t.toNNReal y).real (particleEvent N D)

theorem displacement_antitone (z : Config N) :
    Antitone (fun i : Fin N => z.val i + (i.val : ℤ)) := by
  cases N with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    rw [Fin.antitone_iff_succ_le]
    intro i
    have h := z.property (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    simp only [Fin.val_succ,Fin.val_castSucc]
    omega

private theorem attempt_bounds (z : Config N) (i j : Fin N) :
    z.val j ≤ (attempt z i).val j ∧ (attempt z i).val j ≤ z.val j + 1 ∧
      (j ≠ i → (attempt z i).val j = z.val j) := by
  dsimp only [attempt]
  split
  · by_cases he : j = i
    · subst j
      simp
    · simp [he]
  · simp

private theorem fold_above (y : Config N) (l : List (Fin N)) :
    ∀ i, y.val i ≤ (l.foldl attempt y).val i := by
  induction l generalizing y with
  | nil => exact fun i => le_rfl
  | cons j l ih => exact fun i => (attempt_bounds y j i).1.trans (ih (attempt y j) i)

private theorem corner_unique (hx : x ∈ corners D) (hw : w ∈ corners D)
    (he : x.2 = w.2) : x = w := by
  rcases le_total x.1 w.1 with h|h
  · exact ((mem_corners.mp hx).2 w (mem_corners.mp hw).1 ⟨h,he.le⟩).symm
  · exact (mem_corners.mp hw).2 x (mem_corners.mp hx).1 ⟨h,he.ge⟩

private theorem last_corner (hD : Fits u N D) {i j : Fin N}
    (h : attempt z i ∈ particleEvent N D) (hx : x ∈ D) (hj : j.val = x.2)
    (hl : z.val j + (j.val : ℤ) < x.1) :
    x ∈ corners D ∧ i.val = x.2 := by
  have hpost := h x hx j hj
  have hstep := attempt_bounds z i j
  have he : j = i := by
    by_contra hne
    rw [hstep.2.2 hne] at hpost
    exact hl.not_ge hpost
  subst j
  refine ⟨mem_corners.mpr ⟨hx,?_⟩,hj⟩
  intro w hw hle
  let k : Fin N := ⟨w.2,(hD.1 w hw).1⟩
  have hwk := h w hw k rfl
  have hi : i ≤ k := Fin.le_def.mpr (hj ▸ hle.2)
  by_cases hki : k = i
  · have hk : w.2 = i.val := congrArg Fin.val hki
    rw [hki] at hwk
    exact Prod.ext (by have := hle.1; omega) (hk.trans hj)
  · rw [(attempt_bounds z i k).2.2 hki] at hwk
    exact (hl.not_ge (hle.1.trans (hwk.trans (displacement_antitone z hi)))).elim

private theorem corner_attempt (hD : Fits u N D)
    (hu : ∀ i : Fin N, u i.val = y.val i + i.val + 1) (hz : ∀ i, y.val i ≤ z.val i)
    {i : Fin N} (hx : x ∈ corners D) (hi : i.val = x.2) :
    attempt z i ∈ particleEvent N D ↔ z ∈ particleEvent N (D.erase x) := by
  constructor
  · intro h w hw j hj
    obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hw
    by_contra! hl
    obtain ⟨hc,he⟩ := last_corner hD h hw hj hl
    exact hne (corner_unique hc hx (he.symm.trans hi))
  intro h w hw j hj
  by_cases hne : w = x
  · subst w
    have he : j = i := Fin.ext (hj.trans hi.symm)
    subst j
    have pred (k : Fin N) (m : ℤ) (hle : m ≤ x.1) (hk : k.val ≤ x.2)
        (hne : (m,k.val) ≠ x) : m ≤ z.val k + k.val := by
      by_cases hm : u k.val ≤ m
      · exact h (m,k.val) (Finset.mem_erase.mpr
          ⟨hne,hD.2 x hw _ ⟨hle,hk⟩ hm⟩) k rfl
      · have := hu k
        have := hz k
        omega
    have hp := pred i (x.1-1) (by omega) hi.le (by intro he; have := congrArg Prod.fst he; simp at this)
    by_cases hn : x.1 ≤ z.val i + i.val
    · exact hn.trans (add_le_add_left (attempt_bounds z i i).1 _)
    have step : (attempt z i).val i = z.val i + 1 := by
      apply (attempt_succeeds_iff z i).mpr
      intro k hk
      have := pred k x.1 le_rfl (by omega) (by
        intro he
        have : k.val = x.2 := congrArg Prod.snd he
        omega)
      omega
    rw [step]
    omega
  exact (h w (Finset.mem_erase.mpr ⟨hne,hw⟩) j hj).trans
    (add_le_add_left (attempt_bounds z i j).1 _)

private theorem other_attempt (hD : Fits u N D) (i : Fin N)
    (hi : ∀ x ∈ corners D, i.val ≠ x.2) :
    attempt z i ∈ particleEvent N D ↔ z ∈ particleEvent N D := by
  constructor
  · intro h x hx j hj
    by_contra! hl
    obtain ⟨hc,he⟩ := last_corner hD h hx hj hl
    exact hi x hc he
  exact fun h x hx j hj => (h x hx j hj).trans (add_le_add_left (attempt_bounds z i j).1 _)

section Count

variable [Nonempty (Fin N)]

private theorem count_congr {A B : Set (Config N)}
    (h : ∀ z : Config N, (∀ i, y.val i ≤ z.val i) → (z ∈ A ↔ z ∈ B)) (k : ℕ) :
    attemptCountMass y A k = attemptCountMass y B k := by
  unfold attemptCountMass
  congr 1
  exact Set.ext fun l => h _ (fold_above y (List.ofFn l))

private theorem count_step (hN : 0 < N) (hD : Fits u N D)
    (hu : ∀ i : Fin N, u i.val = y.val i + i.val + 1) (k : ℕ) :
    (attemptCountMass y (particleEvent N D) (k+1) -
      attemptCountMass y (particleEvent N D) k) * (N : ℝ) =
      ∑ x ∈ corners D, (attemptCountMass y (particleEvent N (D.erase x)) k -
        attemptCountMass y (particleEvent N D) k) := by
  let c (S : Shape) := attemptCountMass y (particleEvent N S) k
  let p (i : Fin N) :=
    attemptCountMass y ((fun z => attempt z i) ⁻¹' particleEvent N D) k
  rw [mul_comm,mul_sub,attemptCountMass_succ hN]
  calc
    ∑ i, p i - (N : ℝ) * c D = ∑ i, (p i - c D) := by
      rw [Finset.sum_sub_distrib]
      simp
    _ = ∑ i : Fin N, ∑ x ∈ corners D,
        if i.val = x.2 then c (D.erase x) - c D else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hx : ∃ x ∈ corners D, i.val = x.2
      · obtain ⟨x,hx,hi⟩ := hx
        rw [Finset.sum_eq_single_of_mem x hx,ite_eq_left hi]
        · exact congrArg (· - c D) (count_congr (fun _ hz =>
            corner_attempt hD hu hz hx hi) k)
        · exact fun w hw hne => ite_eq_right fun he =>
            hne (corner_unique hw hx (he.symm.trans hi))
      push Not at hx
      have he : p i = c D := count_congr (fun _ _ => other_attempt hD i hx) k
      rw [he,sub_self,Finset.sum_eq_zero (fun x hx' => ite_eq_right (hx x hx'))]
    _ = ∑ x ∈ corners D, (c (D.erase x) - c D) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      let i : Fin N := ⟨x.2,(hD.1 x (mem_corners.mp hx).1).1⟩
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact ite_eq_left rfl
      · exact fun j _ hne => ite_eq_right fun he => hne (Fin.ext he)

private theorem series_step (hN : 0 < N) (hD : Fits u N D)
    (hu : ∀ i : Fin N, u i.val = y.val i + i.val + 1) (s : ℝ) :
    (attemptMassSeries (fun k => attemptCountMass y (particleEvent N D) (k+1)) s -
      attemptMassSeries (attemptCountMass y (particleEvent N D)) s) * (N : ℝ) =
      ∑ x ∈ corners D, (attemptMassSeries (attemptCountMass y (particleEvent N (D.erase x))) s -
        attemptMassSeries (attemptCountMass y (particleEvent N D)) s) := by
  let c (S : Shape) := attemptCountMass y (particleEvent N S)
  have hs (S : Shape) : Summable (fun k => attemptSeriesWeight s k * c S k) :=
    summable_attemptSeriesWeight_mul _ (norm_attemptCountMass_le_one _ _) s
  have hs' := summable_attemptSeriesWeight_mul (fun k => c D (k+1))
    (fun k => norm_attemptCountMass_le_one _ _ (k+1)) s
  unfold attemptMassSeries
  rw [← mul_sub,mul_assoc,← hs'.tsum_sub (hs D),← tsum_mul_right]
  simp_rw [← mul_sub (Real.exp (-s))]
  rw [← Finset.mul_sum]
  congr 1
  calc
    _ = ∑' k, ∑ x ∈ corners D, (attemptSeriesWeight s k * c (D.erase x) k -
        attemptSeriesWeight s k * c D k) := by
      refine tsum_congr fun k => ?_
      rw [← mul_sub,mul_assoc,count_step hN hD hu,Finset.mul_sum]
      simp only [mul_sub,c]
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun x _ => (hs (D.erase x)).sub (hs D))]
      exact Finset.sum_congr rfl fun x _ => (hs (D.erase x)).tsum_sub (hs D)

end Count

theorem particle_solves (hN : 0 < N) (y : Config N) (u : ℕ → ℤ)
    (hu : ∀ i : Fin N, u i.val = y.val i + i.val + 1) :
    Solves u N (particleProb y) := by
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  intro D hD
  refine ⟨?_,?_,?_⟩
  · have he : y ∈ particleEvent N D ↔ D = ∅ := by
      constructor
      · intro hy
        by_contra hn
        obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hn
        obtain ⟨hi,hx'⟩ := hD.1 x hx
        let i : Fin N := ⟨x.2,hi⟩
        have h₁ := hy x hx i rfl
        have h₂ : u x.2 = y.val i + i.val + 1 := hu i
        omega
      · rintro rfl
        simp [particleEvent]
    rw [particleProb,Real.toNNReal_zero,law_zero,measureReal_def,Measure.dirac_apply,
      Set.indicator]
    simp [he,apply_ite ENNReal.toReal]
  · exact ((continuous_law_real_apply y (particleEvent N D)).comp
      (show Continuous Real.toNNReal by fun_prop)).continuousOn
  intro t ht
  have hd := hasDerivAt_law_attemptMassSeries hN y (particleEvent N D) ht
  rw [series_step hN hD hu] at hd
  convert hd using 1
  · rfl
  simp only [rate,particleProb,law_real_eq_attemptMassSeries hN,Real.coe_toNNReal t ht.le]

end
end KPZ.Corner
