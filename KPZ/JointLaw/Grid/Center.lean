module

public import KPZ.JointLaw.Brownian.Combined
public import KPZ.Horizon.Pair
public import KPZ.JointLaw.Basic

@[expose] public section

namespace KPZ.JointLaw.Branch

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
noncomputable section

open Profiles Drift

variable {σ : LineLaw} {z s t u v a b r d p q : ℝ} {m n : ℕ}

open KPZDirectedLandscape Intrinsic Geodesics Comparison.Endpoint

variable {x y h c D B Δ : ℝ} {f g F H K U V : Line}

def quiet (z Δ b : ℝ) (f : Line) : Prop :=
  ∀ x ∈ Icc (z-Δ) z, |f x - f z| ≤ b

theorem quiet_bound (h : Brownian.Law σ 2) (u z : ℝ) (hΔ : 0 < Δ) :
    Except (σ : Measure Line) (4*exp 1*exp (-u)) (quiet z Δ (2*(√Δ*u))) := by
  have he := Jump.local_oscillation h (z-Δ) u hΔ
  rw [sub_add_cancel] at he
  apply he.imp
  intro f hf x hx
  rw [two_mul]
  apply (abs_sub_le _ (f (z-Δ)) _).trans
  exact add_le_add (hf x hx) ((abs_sub_comm _ _).le.trans (hf z
    (right_mem_Icc.mpr (by linarith))))

def ahead (z a d t : ℝ) (f g : Line) : Prop :=
  ∀ s ∈ Icc 0 t, f (z-s)-f z + (g (z-s)-g z) ≤ a+d*s

def regular (p z Δ b a d t : ℝ) (w : Line × Line) (U V : Line) : Prop :=
  let f := w.1 - linearDrift p
  quiet z Δ b f ∧ quiet z Δ b V ∧
    (ahead z a d t f U → f ∈ rightTest a d z t V →
      w.2 (z-Δ) - w.1 (z-Δ) = w.2 z - w.1 z)

theorem measurable_regular (p z Δ b a d t : ℝ) :
    MeasurableSet {w : (Line × Line) × Line × Line | regular p z Δ b a d t w.1 w.2.1 w.2.2} := by
  have hq : IsClosed {f | quiet z Δ b f} := by
    simp only [quiet,ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have hg : IsClosed {v : Line × Line | ahead z a d t v.1 v.2} := by
    simp only [ahead,ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have hr := closed_rightTest a d z t
  let F (w : (Line × Line) × Line × Line) := w.1.1 - linearDrift p
  let A := {w : (Line × Line) × Line × Line |
        w.1.2 (z-Δ)-w.1.1 (z-Δ) = w.1.2 z-w.1.1 z}
  have hA : MeasurableSet A := (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have hf : Measurable F := measurable_fst.fst.sub_const _
  simp only [regular,imp_iff_not_or]
  exact (hq.measurableSet.preimage hf).inter
    ((hq.measurableSet.preimage measurable_snd.snd).inter
      ((hg.measurableSet.preimage (hf.prodMk measurable_snd.fst)).compl.union
        ((hr.measurableSet.preimage (hf.prodMk measurable_snd.snd)).compl.union hA)))

theorem record (hpg : p < q) (hd : q-p ≤ d) (hΔ : 0 < Δ) (ha : 2*b ≤ a)
    (hf : Sublinear f) (hg : Sublinear g) (hf' : quiet z Δ b f) (hg' : quiet z Δ b g)
    (hne : (Horizon.pair p q (f,g)).2 (z-Δ) - (Horizon.pair p q (f,g)).1 (z-Δ) ≠
        (Horizon.pair p q (f,g)).2 z - (Horizon.pair p q (f,g)).1 z) (s : ℝ) (hs : 0 ≤ s) :
    g (z-s)-g z - (f (z-s)-f z) ≤ a+d*s := by
  have hd' : 0 ≤ d := by linarith
  by_cases h : s ≤ Δ
  · have hh : z-s ∈ Icc (z-Δ) z := ⟨by linarith,by linarith⟩
    linarith only [(abs_le.mp (hf' _ hh)).1,(abs_le.mp (hg' _ hh)).2,ha,mul_nonneg hd' hs]
  rw [Horizon.pair_second,Horizon.pair_second] at hne
  have hx : z-Δ ≤ z := by linarith
  have hm : Horizon.upper p q f g (z-Δ) - (f (z-Δ)+p*(z-Δ)) ≠
      Horizon.upper p q f g z - (f z+p*z) := by
    simp only [Horizon.pair,ContinuousMap.add_apply,linearDrift_apply] at hne
    intro he
    exact hne (by linarith)
  obtain ⟨x,hx,he⟩ := Horizon.difference hpg hf hg hx hm
  have hl := Horizon.upper_lower hpg hf hg (z-s)
  have hu := Horizon.upper_mono hpg hf hg (show z-s ≤ x by linarith [hx.1])
  have hk := mul_le_mul_of_nonneg_right hd hs
  have hj := mul_nonneg (sub_nonneg.mpr hpg.le) (sub_nonneg.mpr hx.2)
  linarith only [hl,hu,he,hk,hj,ha,(abs_le.mp (hf' _ hx)).1,(abs_le.mp (hg' _ hx)).2]

theorem pair_regular (hpq : p < q) (hd : q-p ≤ d) (hΔ : 0 < Δ) (ha : 2*b ≤ a)
    (hf : Sublinear f) (hg : Sublinear g) (hf' : quiet z Δ b f) (hg' : quiet z Δ b g)
    (hv : quiet z Δ b V)
    (he : ¬ ((g,f,-U) ∈ leftTest a d z t ∧ f ∈ rightTest a d z t V)) :
    regular p z Δ b a d t (Horizon.pair p q (f,g)) U V := by
  unfold regular
  dsimp only
  rw [show (Horizon.pair p q (f,g)).1 - linearDrift p = f from add_sub_cancel_right _ _]
  refine ⟨hf',hv,fun hh hr => ?_⟩
  by_contra hn
  apply he
  refine ⟨?_,hr⟩
  intro s hs
  simp only [barrier,pos,lift,Prod.map_fst,Prod.map_snd,max_le_iff,Drift.gap,ContinuousMap.neg_apply]
  constructor
  · linarith only [record hpq hd hΔ ha hf hg hf' hg' hn s hs.1]
  linarith only [hh s hs]

end
end KPZ.JointLaw.Branch
