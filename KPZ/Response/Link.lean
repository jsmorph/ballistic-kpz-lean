module

public import KPZ.Response.LegalCut

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

namespace Marks

open Intervals

def Link (j x y : ℤ) (k : ℕ) : Prop :=
  (x ≠ j ∧ x = y ∧ k = 0) ∨
  (x = j ∧ ((y = j ∧ k = 1) ∨ (y = j-1 ∨ y = j+1) ∧ k = 0))

variable {j x y z w : ℤ} {k l : ℕ} {p : Slices}

theorem Link.skip (h : x ≠ j) : Link j x x 0 := Or.inl ⟨h,rfl,rfl⟩
theorem Link.stay (j : ℤ) : Link j j j 1 := Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
theorem Link.down (j : ℤ) : Link j j (j-1) 0 := Or.inr ⟨rfl,Or.inr ⟨Or.inl rfl,rfl⟩⟩
theorem Link.up (j : ℤ) : Link j j (j+1) 0 := Or.inr ⟨rfl,Or.inr ⟨Or.inr rfl,rfl⟩⟩

theorem Link.path (h : Link j x y k) : Leg [j] x y k := by
  rcases h with ⟨_,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩|⟨rfl|rfl,rfl⟩⟩
  · exact Leg.wait _ _
  · exact ⟨[.stay],.act .stay (.nil _),rfl,le_rfl⟩
  · exact ⟨[.left],.act .left (.nil _),rfl,le_rfl⟩
  · exact ⟨[.right],.act .right (.nil _),rfl,le_rfl⟩

theorem Link.mono (h : Link j x y k) (g : Link j z w l) (hxz : x < z) : y ≤ w := by
  unfold Link at *
  omega

theorem Link.unique (h : Link j x y k) (g : Link j x y l) : k = l := by
  unfold Link at *
  omega

theorem ring_depth (j x : ℤ) : FiniteDepth (ring j) x := by
  refine ⟨1,fun B => ?_⟩
  obtain ⟨w,hp,he⟩ := depth_attained (ring j B) x
  exact he.le.trans (hp.length_le.trans (restrict_sublist B [j]).length_le)

theorem Link.of_score (hk : passageScore x y (ring j) = ↑k) : Link j x y k := by
  obtain ⟨B,w,hp,e,s⟩ := score_has_path hk
  obtain ⟨v,hv,hvw,hsv,_⟩ := hp.insert (restrict_sublist B [j])
  have hle : score v ≤ k := by
    have hr : ring j {j} = [j] := by simp [ring,slab,restrict_cons]
    have h : (score v : WithBot ℕ) ≤ passageScore x y (ring j) :=
      (Reversal.score_threshold (ring_depth j x)).mpr
        ⟨{j},v,hr.symm ▸ hv,hvw.trans e,le_rfl⟩
    rw [hk] at h
    exact WithBot.coe_le_coe.mp h
  rw [← e,← hvw,← (le_antisymm hle (s.ge.trans hsv))]
  cases hv with
  | skip h hq => cases hq; exact Link.skip h.symm
  | act a hq =>
    cases hq
    cases a
    · exact Link.stay _
    · exact Link.down _
    · exact Link.up _

theorem Link.score (h : Link j x y k) : passageScore x y (ring j) = ↑k := by
  have hr : ring j {j} = [j] := by simp [ring,slab,restrict_cons]
  obtain ⟨m,hm,_⟩ := score_above
    ((Reversal.score_threshold (ring_depth j x) (y := y) (k := k)).mpr
      ⟨{j},hr.symm ▸ h.path⟩)
  exact hm.trans (congrArg _ (Link.of_score hm |>.unique h))

def BestLink (j x y : ℤ) (p : Slices) : Prop :=
  ∃ k, Link j x y k ∧ seed x (before j p).2 = k + seed y p.2

def LastLink (j x y : ℤ) (p : Slices) :=
  BestLink j x y p ∧ ∀ z, BestLink j x z p → z ≤ y

theorem lastLink_exists (h : Marked p) (j x : ℤ) : ∃ y, LastLink j x y p := by
  let S := {y | BestLink j x y p}
  obtain ⟨y,k,hk,he⟩ := (h.back j).seed_attained x
  have hs : S.Nonempty := ⟨y,k,Link.of_score hk,he⟩
  have hf : S.Finite := (window x 1).finite_toSet.subset (by
    rintro u ⟨k,hl,_⟩
    apply mem_window.mpr
    unfold Link at hl
    omega)
  exact ⟨sSup S,hs.csSup_mem hf,fun _ hw => le_csSup hf.bddAbove hw⟩

theorem LastLink.unique (h : LastLink j x y p) (g : LastLink j x z p) : y = z :=
  le_antisymm (g.2 _ h.1) (h.2 _ g.1)

theorem Link.continue_le (h : Link j x y k) (hp : Marked p) :
    (k:ℝ) + flatLevel y p.2 ≤ flatLevel x (before j p).2 := by
  unfold flatLevel
  exact_mod_cast (hp.back j).seed_le h.score

theorem flat_before_eq (h : Marked p) (hj : x ≠ j) :
    flatLevel x (before j p).2 = flatLevel x p.2 := by
  obtain ⟨y,⟨k,hk,he⟩,_⟩ := lastLink_exists h j x
  unfold Link at hk
  have hx : x = y := by omega
  have h0 : k = 0 := by omega
  simp [flatLevel,he,← hx,h0]

end Marks

end Response

end
end KPZ
