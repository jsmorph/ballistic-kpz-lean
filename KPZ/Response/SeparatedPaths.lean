module

public import KPZ.Response.ProbeGrid

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Harris ProbabilityTheory

namespace Ramp

open Exposure Usable Calibration

variable {t : ℝ≥0} {n L R : ℕ} {D p : ℝ} {x z : ℤ} {B : Box}

namespace Exterior

variable {e : Exterior} {w : List Move} {r : Sequence n}

theorem usable {u : Itinerary n} {i : Fin n} (ht : 0 < t) (hD : 0 ≤ D)
    (h : e.Through r (beta t) x (joined u)) (hf : Follows x u r)
    (hl : e.full r ≤ e.deleted B r + beta t/2)
    (hg : Good t D (cuts x u i.castSucc) (cuts x u i.succ) (score (u i))) (L : ℕ) :
    r ∈ e.opportunity B (beta t) (test t D L (i,index t (cuts x u i.castSucc))) := by
  refine ⟨hl,?_⟩
  intro s hs
  obtain ⟨hx,hy⟩ := core ht hD hg
  obtain ⟨v,hv,he,hscore⟩ := hs _ hx _ hy
  obtain ⟨q,hq,he',hle,_⟩ := hv.insert (restrict_sublist _ s)
  apply le_trans (add_le_add_left (e.lower B r) _)
  apply h.substitute hf (beta_pos _).le hq (he'.trans he)
  apply le_trans _ (Nat.cast_le.mpr hle)
  apply le_trans _ hscore
  unfold target
  linarith only [hg.2]

theorem frequent (ht : 0 < t) (hD : 0 ≤ D)
    (h : e.Through r (beta t) x w) (hl : e.full r ≤ e.deleted B r + beta t/2)
    (hw : inside (window z R) x w)
    (hs : (n:ℝ) * (speed*t - beta t) ≤ score w)
    (hm : ManySteps t D (index t x) r) (L : ℕ) :
    r ∈ Frequent n (tests t n z R) (fun i => e.opportunity B (beta t) (test t D L i)) := by
  obtain ⟨u,hf,rfl⟩ := path_follows h.1
  rw [cuts_score] at hs
  obtain ⟨T,hT,hg⟩ := hm _ _ rfl (cuts_steps hf) hs
  let f (i : Fin n) := (i,index t (cuts x u i.castSucc))
  refine ⟨T.image f,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image_of_mem _
      ((cuts_visits _ _ _).mem hw)⟩
  · have hi : Function.Injective f := fun _ _ he => congrArg Prod.fst he
    rwa [Finset.card_image_of_injective T hi]
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact usable ht hD h hf hl (hg i hi) L

def separated (e : Exterior) (B : Box) (t : ℝ≥0) (n : ℕ) (z : ℤ) (R : ℕ) :=
  {r : Sequence n | (∃ x w, e.Through r (beta t) x w ∧ inside (window z R) x w ∧
    (n:ℝ) * (speed*t - beta t) ≤ score w) ∧
    ∃ y v, e.Through r (beta t) y v ∧ inside (B \ window z (2*R)) y v}

theorem separated_subset (ht : 0 < t) (hD : 0 ≤ D) (e : Exterior)
    (B : Box) (n : ℕ) (z : ℤ) (R L : ℕ) :
    e.separated B t n z R ⊆
      {r | ¬∀ a ∈ window z R, ManySteps t D (index t a) r} ∪
      Frequent n (tests t n z R)
        (fun i => e.opportunity (B \ window z (2*R)) (beta t) (test t D L i)) := by
  rintro r ⟨⟨x,w,h,hw,hs⟩,y,v,hv,hd⟩
  refine or_iff_not_imp_left.mpr fun he => ?_
  have hm : ∀ a ∈ window z R, ManySteps t D (index t a) r := not_not.mp he
  exact frequent ht hD h (hv.avoids hd) hw hs (hm x ((visits.start _ _).mem hw)) L

end Exterior

def Available (t : ℝ≥0) (D p : ℝ) (L : ℕ) :=
  ∀ c : ℤ, p ≤ (historyLaw (window c (L*cellSize t)) t).real
    (forcing c (coreSize t D) (target t D))

def error (t : ℝ≥0) (p : ℝ) (n R L : ℕ) :=
  (2*(R:ℝ)+1)*exp (-(n:ℝ)) +
    4*√(n*(2*(R/(cellSize t:ℝ))+5)*(4*(L:ℝ)+1)) / (p*n)

theorem separated_bound (ht : 0 < t) (hD : 0 ≤ D) (hp : 0 < p) (hn : 0 < n)
    (hR : (L+1)*cellSize t ≤ R) (hB : window z (2*R) ⊆ B)
    (htest : Available t D p L)
    (hm : (law B t n).real {r | ¬∀ a ∈ window z R, ManySteps t D (index t a) r} ≤
      (window z R).card * exp (-(n:ℝ))) (e : Exterior) :
    (law B t n).real (e.separated B t n z R) ≤ error t p n R L := by
  let A := B \ window z (2*R)
  let S := tests t n z R
  let P : Fin n × ℤ → Probe n := test t D L
  have hs : ∀ i ∈ S, (P i).region ⊆ B := fun _ hi => (contained ht hR D hi).trans hB
  have hd : ∀ i ∈ S, Disjoint (P i).region A := by
    intro i hi
    exact Finset.disjoint_left.mpr fun x hx hx' =>
      (Finset.mem_sdiff.mp hx').2 (contained ht hR D hi hx)
  have h := e.bound (overlap ht L D S) hs (Finset.sdiff_subset) hd
    (beta_pos t) hp hn (fun i _ => htest (center t i.2))
    (fun i _ => forcing_mono _ _ _)
  have hc : (S.card:ℝ) ≤ n * (2*(R/(cellSize t:ℝ))+5) := by
    simp only [S,tests,Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (grid_card ht z R) (Nat.cast_nonneg _)
  apply le_trans (measureReal_mono (e.separated_subset ht hD B n z R L))
  apply le_trans (measureReal_union_le _ _)
  unfold error
  refine add_le_add ?_ (h.trans ?_)
  · simpa only [window_card,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using hm
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc (by positivity)))
    (by norm_num)) (by positivity)

/-- Two near paths crossing a block, one confined to a central interval
and the other outside the doubled interval, force repeated opportunities
for a local score increase.  The bound is uniform in both exterior histories. -/
theorem separated_paths (hg : BetaGrowth) (hk : LocalKernel 0.99) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ≥0 in atTop, ∀ {p : ℝ} {n R L : ℕ} {z : ℤ} {B : Box},
      0 < p → 0 < n → (L+1)*cellSize t ≤ R → window z (2*R) ⊆ B → Available t D p L →
      ∀ e : Exterior, (law B t n).real (e.separated B t n z R) ≤ error t p n R L := by
  obtain ⟨D,hD,h⟩ := finite_panels hg hk
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_gt_atTop 0,h] with t ht hm p n R L z B hp hn hR hB hf
  exact separated_bound ht hD.le hp hn hR hB hf (hm B (window z R) n)

end Ramp

end Response

end
end KPZ
