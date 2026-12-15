module

public import KPZ.Reference.Diagonal

@[expose] public section

namespace KPZ.Reference

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability

open Profiles KPZDirectedLandscape Intrinsic Drift Geodesics Set

variable {x : Row} {f : Line} {τ : Time} {p y M : ℝ}
  {F : Passage} {z : ℕ → Environment} {k κ : ℕ → ℕ}

def KernelLimit (τ : Time) (z : ℕ → Environment) (F : Passage) (κ : ℕ → ℕ) :=
  ∀ (y : ℚ) (k : ℕ → ℕ) (i : ℕ → ℤ) (r : ℝ), Tendsto k atTop atTop →
    Tendsto (fun j => position (κ (k j)) (i j)) atTop (𝓝 r) →
    Tendsto (fun j => kernel τ.val y (κ (k j)) (z (κ (k j))) (i j)) atTop
      (𝓝 (fieldAt F 0 τ.val τ.property r y))

def trial (p : ℝ) (n : ℕ) (x : Row) (f : Line) (z : ℕ → Environment) : State :=
  (input p n (x,f),z n)

def valueAt (p h y : ℝ) (x : Row) (f : Line) (z : ℕ → Environment) (n : ℕ) :=
  scaledOutput h y n (trial p n x f z)

def bid (p h y : ℝ) (x : Row) (f : Line) (z : ℕ → Environment) (n : ℕ) (i : ℤ) :=
  scaledInput p n (x,f) i + kernel h y n (z n) i

theorem bid_le {n : ℕ} {i : ℤ} {h : ℝ} (hi : i ∈ starts h y n) :
    bid p h y x f z n i ≤ valueAt p h y x f z n := kernel_lower (trial p n x f z) hi

theorem bid_max (p h y : ℝ) (x : Row) (f : Line) (z : ℕ → Environment) (n : ℕ) :
    ∃ i ∈ starts h y n, valueAt p h y x f z n = bid p h y x f z n i :=
  kernel_attained (trial p n x f z) h y n

theorem bid_limit (hx : Regular x) (hf : f 0 = 0) (hκ : Tendsto κ atTop atTop) (hz : KernelLimit τ z F κ)
    (p : ℝ) (y : ℚ) {i : ℕ → ℤ} {r : ℝ} (hk : Tendsto k atTop atTop)
    (hi : Tendsto (fun j => position (κ (k j)) (i j)) atTop (𝓝 r)) :
    Tendsto (fun j => bid p τ.val y x f z (κ (k j)) (i j)) atTop
      (𝓝 (offer τ (addDrift (linearDrift p) (f,F)) y r)) := by
  have ht := hx.input_limit p f (j := i) (hκ.comp hk) hi
  rw [hf,sub_zero] at ht
  exact ht.add (hz y k i r hk hi)

theorem bid_local (hx : Regular x) (hf : Sublinear f) {g : Line} (hg : Sublinear g)
    (h p y : ℝ)
    (z : ℕ → Environment) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ i ∈ starts h y n,
      bid p h y x f z n i + |position n i|/2 ≤
        B + max (valueAt (p+1) h y x g z n) (valueAt (p-1) h y x g z n) := by
  obtain ⟨B,hB,hu⟩ := hx.domination hf hg p
  refine ⟨B,hB,?_⟩
  filter_upwards [hu] with n hn i hi
  have he := add_le_add_left (hn i) (kernel h y n (z n) i)
  unfold bid
  rw [add_right_comm,add_assoc B,← max_add_add_right] at he
  exact he.trans (add_le_add_right (max_le_max (bid_le (x := x) (f := g) (z := z) (p := p+1) hi)
    (bid_le (x := x) (f := g) (z := z) (p := p-1) hi)) B)

theorem bid_compact (hx : Regular x) (hf : f 0 = 0) (hκ : Tendsto κ atTop atTop) (hz : KernelLimit τ z F κ)
    (hl : localized τ (addDrift (linearDrift p) (f,F))) (y : ℚ)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, |position (κ n) i| ≤ R →
      bid p τ.val y x f z (κ n) i < Profiles.evolve τ (addDrift (linearDrift p) (f,F)) y + ε := by
  by_contra hh
  rw [not_eventually] at hh
  obtain ⟨k,hk,he⟩ := extraction_of_frequently_atTop hh
  push Not at he
  choose i hi h using he
  obtain ⟨r,_,v,hv,ht⟩ := (isCompact_Icc (a := -R) (b := R)).tendsto_subseq
    (x := fun n => position (κ (k n)) (i n)) (fun n => abs_le.mp (hi n))
  have hs := bid_limit hx hf hκ hz p y (i := i ∘ v) (k := k ∘ v)
    (hk.comp hv).tendsto_atTop ht
  have hu := (hl.maximizes y).2 (mem_range_self r)
  obtain ⟨n,hn⟩ := (hs.eventually_lt_const (lt_add_of_le_of_pos hu hε)).exists
  exact hn.not_ge (h (v n))

theorem bid_lower (hx : Regular x) (hf : f 0 = 0) (hκ : Tendsto κ atTop atTop) (hz : KernelLimit τ z F κ)
    (hl : localized τ (addDrift (linearDrift p) (f,F))) (y : ℚ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Profiles.evolve τ (addDrift (linearDrift p) (f,F)) y - ε <
      valueAt p τ.val y x f z (κ n) := by
  obtain ⟨r,hr⟩ := (hl.maximizes y).1
  have ht := bid_limit hx hf hκ hz p y (k := id) (i := site r ∘ κ) tendsto_id ((site_limit r).comp hκ)
  rw [hr] at ht
  filter_upwards [hκ.eventually (reachable τ.property y r),ht.eventually_const_lt (sub_lt_self _ hε)]
    with n hn h using h.trans_le (bid_le (x := x) (f := f) (z := z) (p := p) hn)

def excess (p h y : ℝ) (x : Row) (f : Line) (z : ℕ → Environment) (n : ℕ) :=
  max (valueAt p h y x f z n) 0

def total (p h y : ℝ) (x : Row) (f : Line) (z : ℕ → Environment) (n : ℕ) :=
  excess (p+1) h y x f z n + excess (p-1) h y x f z n

theorem eventually_close (hx : Regular x) (hf : f 0 = 0) (hs : Sublinear f)
    {g : Line} (hg : Sublinear g) (hκ : Tendsto κ atTop atTop) (hz : KernelLimit τ z F κ)
    (hl : localized τ (addDrift (linearDrift p) (f,F))) (y : ℚ)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, total p τ.val y x g z (κ n) ≤ M →
      dist (valueAt p τ.val y x f z (κ n))
        (Profiles.evolve τ (addDrift (linearDrift p) (f,F)) y) < ε := by
  obtain ⟨B,_,hb⟩ := bid_local hx hs hg τ.val p y z
  let A := Profiles.evolve τ (addDrift (linearDrift p) (f,F)) y - ε
  filter_upwards [hκ.eventually hb,bid_compact hx hf hκ hz hl y (2*(B+M-A)) hε,bid_lower hx hf hκ hz hl y hε]
    with n hu hc hd he
  obtain ⟨i,hi,hi'⟩ := bid_max p τ.val y x f z (κ n)
  have hm : max (valueAt (p+1) τ.val y x g z (κ n)) (valueAt (p-1) τ.val y x g z (κ n)) ≤ M := by
    refine le_trans ?_ he
    unfold total excess
    exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _)))
      ((le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _)))
  have hb := hu i hi
  rw [← hi'] at hb
  have hr : |position (κ n) i| ≤ 2*(B+M-A) := by
    unfold A
    linarith only [hb,hm,hd]
  have ht := hi'.trans_lt (hc i hr)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end
end KPZ.Reference
