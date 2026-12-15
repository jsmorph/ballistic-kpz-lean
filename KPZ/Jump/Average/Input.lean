module

public import KPZ.Jump.Average.Rare

@[expose] public section

namespace KPZ.Jump

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Profiles KPZDirectedLandscape Intrinsic Geodesics Drift Comparison.Endpoint Set
open ProbabilityTheory Spatial

variable {F : Passage} {ν : FieldLaw} {σ : LineLaw} {τ : Time} {w : Pair} {f g : Line}
  {a b c d e l p q r s t u v x y z α β δ ε η : ℝ}
  {B C D H K L M N Q R U X Y Z : ℝ} {A T V : ℝ≥0} {i j n m k : ℕ}
open Response (NormBound)

namespace Average

open Fixed

variable {P Q₀ : FieldLaw} {ρ : ProbabilityMeasure ℝ} {μ μ' : Measure Duo}
    {S T₀ : Set ℝ} {θ : Params}

def input (τ : Time) (M : ℝ) (w : Triple) : Duo × Passage × Passage :=
  (anchor (-M-2) (step τ w.1),w.2)

theorem input_law (σ : LineLaw) (ν P Q : FieldLaw) (τ : Time) (M : ℝ) :
    MeasurePreserving (input τ M) ((σ.prod ν).prod (Q.prod P) : Measure Triple)
      ((base σ ν τ M).prod (Q.prod P : Measure (Passage × Passage))) :=
  (source_law _ _ _ _).prod (MeasurePreserving.id _)

theorem input_eq (hM : 1 ≤ M) (W : ℝ) (w : Triple)
    (hi : ∀ i, Captured θ.s M (θ.z i+W) (-w.1.1,w.2.1))
    (ho : ∀ j, Captured θ.t M (θ.x j) (Profiles.update τ w.1,w.2.2)) :
    vectorIntegrand τ θ.s θ.t θ.α θ.x θ.β θ.z W w =
      probe θ (Icc (-M) M) (Icc (-M) M) (W,input τ M w) := by
  let d := w.1.1 (-M-2)
  have hM' : -M ≤ M := by linarith
  have ht : future θ (Icc (-M) M) (W,input τ M w) =
      fun j => Profiles.evolve θ.t (Profiles.evolve τ w.1,w.2.2) (θ.x j) - d := by
    funext j
    have hf : Profiles.evolve θ.t (Profiles.evolve τ w.1,w.2.2) (θ.x j) =
        localOutput θ.t (-M) M (Profiles.evolve τ w.1,w.2.2) (θ.x j) :=
      (ho j).output (g := Profiles.evolve τ w.1) (c := Profiles.evolve τ w.1 0) (by simp)
    rw [hf,sub_eq_add_neg]
    exact local_shift hM' θ.t (θ.x j) (f := rebase (Profiles.evolve τ w.1) d)
      (fun _ _ => sub_eq_add_neg _ _) _
  have hs : past θ (Icc (-M) M) (W,input τ M w) =
      fun i => -Profiles.evolve θ.s (-w.1.1,w.2.1) (θ.z i+W) - d := by
    funext i
    rw [(hi i).base]
    change -localOutput θ.s (-M) M (-rebase w.1.1 d,w.2.1) (θ.z i+W) = _
    have he (x) (_ : x ∈ Icc (-M) M) : (-rebase w.1.1 d) x = (-w.1.1) x + d := by
      simp [rebase]; ring
    rw [local_shift hM' θ.s _ he]
    ring
  rw [probe,ht,hs]
  exact (vectorCharacter_sub θ.balanced
    (fun j => Profiles.evolve θ.t (Profiles.evolve τ w.1,w.2.2) (θ.x j)) (fun i =>
    -Profiles.evolve θ.s (-w.1.1,w.2.1) (θ.z i+W)) d).symm

theorem input_agree (h : Normalized σ ν) (τ : Time)
    (hp : Controls σ P θ.t u K M) (hq : Controls σ Q₀ θ.s u K M) (W : ℝ)
    (hx : ∀ j, |θ.x j| ≤ K) (hz : ∀ i, |θ.z i+W| ≤ K) :
    Except ((σ.prod ν).prod (Q₀.prod P) : Measure Triple) (θ.m*error u + θ.n*error u)
      (fun w => vectorIntegrand τ θ.s θ.t θ.α θ.x θ.β θ.z W w =
        probe θ (Icc (-M) M) (Icc (-M) M) (W,input τ M w)) := by
  have hl : MeasurePreserving (fun w : Triple => (-w.1.1,w.2.1))
      ((σ.prod ν).prod (Q₀.prod P) : Measure Triple) (σ.prod Q₀) :=
    ((Flat.neg_law h.brownian).comp measurePreserving_fst).prod measurePreserving_fst
  have hr : MeasurePreserving (fun w : Triple => (Profiles.update τ w.1,w.2.2))
      ((σ.prod ν).prod (Q₀.prod P) : Measure Triple) (σ.prod P) :=
    (Flat.update_law h τ).prod measurePreserving_snd
  have hi := all_except (S := Finset.univ) (P := fun (i : Fin θ.m) (w : Triple) =>
    Captured θ.s M (θ.z i+W) (-w.1.1,w.2.1)) (fun i _ => (hq.capture _ (hz i)).pull hl)
  have ho := all_except (S := Finset.univ) (P := fun (j : Fin θ.n) (w : Triple) =>
    Captured θ.t M (θ.x j) (Profiles.update τ w.1,w.2.2)) (fun j _ => (hp.capture _ (hx j)).pull hr)
  simp only [Finset.card_univ,Fintype.card_fin,Finset.mem_univ,forall_true_left] at hi ho
  exact (hi.and ho).imp (fun w hw => input_eq hp.size W w hw.1 hw.2)

end Average

end
end KPZ.Jump
