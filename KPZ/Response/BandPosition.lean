module

public import KPZ.Response.BandCommon

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

variable {u v a b H M W L : ℝ} {y : Input} {B D : Box}
    {x : ℤ} {w : List Move} {n : ℕ} {r : History}

theorem relaxed_box (hy : Regular y) (hB : B ⊆ D) (h : y ∈ relaxed u v B H) :
    y ∈ relaxed u v D H := by
  obtain ⟨a,b,hab,x,w,hp,hx,he,hs⟩ := h
  let c := project u v a
  let d := project u v b
  have hsub : (read y c d B).Sublist (read y c d D) := by
    rw [← hy.consistent c d B D hB]
    exact List.filter_sublist
  obtain ⟨q,hq,h₁,h₂,_⟩ := hp.insert hsub
  exact ⟨a,b,hab,x,q,hq,hB hx,h₁.symm ▸ hB he,hs.trans (Nat.cast_le.mpr h₂)⟩

theorem common.strict (h : common u v D H y) : ∃ M < H, common u v D M y := by
  have hd := h D (Finset.Subset.refl _) D (Finset.Subset.refl _)
  simp only [paired,Set.mem_iInter,not_forall] at hd
  obtain ⟨n,hn⟩ := hd
  obtain ⟨M,hm,hm'⟩ := exists_between (lower_lt H n)
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hm)
  have he : lower H n ≤ lower M j := by unfold lower at *; linarith
  refine ⟨M,hm',?_⟩
  intro B hB E hE hp
  obtain ⟨⟨r,q⟩,⟨hr,hq⟩,hr',hq',hle⟩ := Set.mem_iInter.mp hp j
  exact hn ⟨(r,q),⟨relaxed_antitone _ _ _ he (relaxed_box hr' hB hr),
    relaxed_antitone _ _ _ he (relaxed_box hq' hE hq)⟩,hr',hq',hle⟩

def grid (u v : ℝ) := Set.range (fun a : ℚ => project u v a)

theorem grid_countable (u v : ℝ) : (grid u v).Countable := Set.countable_range _

theorem grid_left (u v : ℝ) : u ∈ grid u v := by
  obtain ⟨a,ha⟩ := exists_rat_lt u
  exact ⟨a,project_left ha.le⟩

theorem grid_bounds (huv : u ≤ v) (ha : a ∈ grid u v) : u ≤ a ∧ a ≤ v := by
  obtain ⟨q,rfl⟩ := ha
  exact ⟨le_max_left _ _,max_le huv (min_le_left _ _)⟩

/-- A free segment with fixed decisions and fixed first and last cuts
in the clock list.  Its limiting cut times may lie on either side of a ring. -/
structure Positioned (u v : ℝ) (B : Box) (H : ℝ) (y : Input) (n : ℕ)
    (r : History) (x : ℤ) (w : List Move) : Prop where
  start : x ∈ B
  finish : endpoint x w ∈ B
  path : Path r x w
  approx : ∀ M < H, ∃ a ∈ grid u v, ∃ b ∈ grid u v, a ≤ b ∧
    (read y u a B).length = n ∧ read y a b B = r ∧ M ≤ earned a b w

theorem Positioned.high (h : Positioned u v B H y n r x w) : y ∈ high u v B H := by
  rw [high_iff]
  intro M hm
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,hab,_,he,hs⟩ := h.approx M hm
  refine ⟨a,b,hab,x,w,show Path (read y _ _ B) x w by rw [he]; exact h.path,h.start,h.finish,?_⟩
  unfold earned at hs
  linarith

theorem positioned (huv : u ≤ v) (hy : Regular y) (h : y ∈ high u v B H) :
    ∃ n r x w, Positioned u v B H y n r x w := by
  let p := read y u v B
  let R := Finset.range (p.length+1)
  let F := R ×ˢ p.sublists.toFinset ×ˢ R
  let P := fun (d : ℕ × History × ℕ) (j : ℕ) =>
    ∃ a ∈ grid u v, ∃ b ∈ grid u v, a ≤ b ∧
      (read y u a B).length = d.1 ∧ read y a b B = d.2.1 ∧
      ∃ x ∈ B, ∃ w, endpoint x w ∈ B ∧ Path d.2.1 x w ∧ score w = d.2.2 ∧
        lower H j ≤ earned a b w
  have hf : ∃ᶠ j in atTop, ∃ d ∈ F, P d j := by
    apply Eventually.frequently
    refine Eventually.of_forall fun j => ?_
    obtain ⟨a,b,hab,x,w,hp,hx,he,hs⟩ := Set.mem_iInter.mp h j
    let c := project u v a
    let d := project u v b
    have ha : u ≤ c := le_max_left _ _
    have hb : d ≤ v := max_le huv (min_le_left _ _)
    have h₁ := (hy.read_mono le_rfl ha (hab.trans hb) B).length_le
    have h₂ := hy.read_mono ha hab hb B
    have h₃ := (Nat.le_add_left _ _).trans ((decision_bound x w).trans
      (hp.length_le.trans h₂.length_le))
    refine ⟨((read y u c B).length,read y c d B,score w),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h₁),Finset.mem_product.mpr
        ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr h₂),
          Finset.mem_range.mpr (Nat.lt_succ_of_le h₃)⟩⟩,
      c,⟨a,rfl⟩,d,⟨b,rfl⟩,hab,rfl,rfl,x,hx,w,he,hp,rfl,?_⟩
    unfold earned c d
    linarith
  obtain ⟨⟨n,r,k⟩,_,h₁⟩ := (frequently_exists_finset F).mp hf
  obtain ⟨_,_,_,_,_,_,_,_,x,hx,w,hw,hp,hk,_⟩ := h₁.exists
  refine ⟨n,r,x,w,hx,hw,hp,?_⟩
  intro M hm
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hm)
  obtain ⟨l,hl,a,ha,b,hb,hab,he,hf,_,_,z,_,_,hz,hs⟩ := frequently_atTop.mp h₁ j
  have hh : M ≤ lower H j := by unfold lower; linarith
  refine ⟨a,ha,b,hb,hab,he,hf,hh.trans ((lower_mono H hl).trans ?_)⟩
  unfold earned at hs ⊢
  rwa [hk,← hz]

theorem Positioned.bound (h : Positioned u v B H y n r x w) (huv : u ≤ v)
    {S : Set ℝ} (hg : grid u v ⊆ S) (hB : B ⊆ D)
    (hm : Margin S D u v W L y) :
    H ≤ L ∧ (W ≤ travel w → H ≤ -4*L) := by
  have hb (M : ℝ) (hM : M < H) : M ≤ L ∧ (W ≤ travel w → M ≤ -4*L) := by
    obtain ⟨a,ha,b,hb,hab,_,he,h₁⟩ := h.approx M hM
    have h₂ := hm a (hg ha) b (hg hb) (grid_bounds huv ha).1 hab (grid_bounds huv hb).2
      x (hB h.start) B hB w (he.symm ▸ h.path)
    exact ⟨h₁.trans h₂.1, fun he => h₁.trans (h₂.2 he)⟩
  constructor
  · by_contra! hn
    obtain ⟨M,he,hf⟩ := exists_between hn
    exact he.not_ge (hb M hf).1
  intro hw
  by_contra! hn
  obtain ⟨M,he,hf⟩ := exists_between hn
  exact he.not_ge ((hb M hf).2 hw)

end Band

end Coordinates

end Response

end
end KPZ
