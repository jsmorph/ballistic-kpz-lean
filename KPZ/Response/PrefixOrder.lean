module

public import KPZ.Response.NearMerger

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

variable {κ : RightList}

open Marks Intervals

namespace Prizes

variable {J : Prizes} {x z : ℤ} {p : Slices} {k : ℕ}

theorem arrive_join (J : Prizes) (h : Legal p) (hk : passageScore x z p.2 = ↑k) :
    J.arrive x p.1 + ↑(k:ℝ) ≤ J.arrive z (join p) := by
  cases he : J.arrive x p.1 using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    obtain ⟨i,hi,l,hl,rfl⟩ := arrive_attained he
    obtain ⟨m,hm,hml⟩ := passage_join h.first h.second (h.depth (J.site i)) hl hk
    apply le_trans _ (le_arrive hi hm)
    rw [← WithBot.coe_add,WithBot.coe_le_coe]
    have : (l:ℝ)+k ≤ (m:ℝ) := by exact_mod_cast hml
    linarith

/-- An optimal rewarded path to z passes through x at the cut. -/
def Via (J : Prizes) (z x : ℤ) (p : Slices) : Prop :=
  ∃ a : ℝ, ∃ k : ℕ, J.arrive x p.1 = ↑a ∧ passageScore x z p.2 = ↑k ∧
    J.arrive z (join p) = ↑(a+k)

theorem via_of_le (h : Legal p) (hk : passageScore x z p.2 = ↑k)
    (hx : J.arrive z (join p) ≠ ⊥)
    (he : J.arrive z (join p) ≤ J.arrive x p.1 + ↑(k:ℝ)) : J.Via z x p := by
  have ha : J.arrive x p.1 ≠ ⊥ := by
    intro ha
    simp [ha] at he
    exact hx he
  refine ⟨J.prefixScore x p,k,arrive_coe ha,hk,?_⟩
  rw [WithBot.coe_add,← arrive_coe ha]
  exact le_antisymm he (J.arrive_join h hk)

theorem via_exists (h : Legal p) (hz : J.arrive z (join p) ≠ ⊥) : ∃ x, J.Via z x p := by
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hz
  obtain ⟨i,hi,k,hk,rfl⟩ := arrive_attained ha.symm
  obtain ⟨x,l,m,hl,hm,rfl⟩ := passage_split h.left h.right h.first h.second (h.depth _) hk
  refine ⟨x,via_of_le h hm hz ?_⟩
  apply le_trans _ (add_le_add_left (le_arrive hi hl) _)
  rw [← ha,← WithBot.coe_add,WithBot.coe_le_coe,Nat.cast_add]
  exact le_of_eq (by ring)

end Prizes

namespace Experiment

variable {e : Experiment κ} {x y z : ℤ} {b r : ℝ} {p q : Slices}

/-- At every cut through the prefixes all maximizing positions for the left
list lie strictly below every maximizing position for the right list. -/
theorem Seam.prefix_order (hs : e.Seam z b (join q)) (h : Legal q)
    (ha : e.A.Via z x q) (hb : e.B.Via (z+1) y q) : x < y := by
  by_contra! hy
  obtain ⟨u,k,hu,hk,hA⟩ := ha
  obtain ⟨v,l,hv,hl,hB⟩ := hb
  obtain ⟨m,n,hm,hn,hmn⟩ := Fields.passage_exchange h.second h.right hy
    (show z ≤ z+1 by omega) hl hk
  have h₁ := lt_of_le_of_lt (add_le_add_left (e.B.arrive_join h hm) (↑b : WithBot ℝ)) hs.1
  have h₂ := lt_of_le_of_lt (e.A.arrive_join h hn) hs.2
  simp only [offer,hA,hB,hu,hv,← WithBot.coe_add,WithBot.coe_lt_coe] at h₁ h₂
  have h₃ : (l:ℝ)+k ≤ m+(n:ℝ) := by exact_mod_cast hmn
  linarith

theorem Near.prefixes (hn : e.Near z p r) (h : Legal q) (he : join q = p.1) :
    (∃ x, e.A.Via z x q) ∧ (∃ y, e.B.Via (z+1) y q) ∧
      ∀ x y, e.A.Via z x q → e.B.Via (z+1) y q → x < y := by
  obtain ⟨b,hs⟩ := hn.1
  rw [← he] at hs
  exact ⟨Prizes.via_exists h hs.left,Prizes.via_exists h hs.right,
    fun _ _ => hs.prefix_order h⟩

end Experiment

end Response

end
end KPZ
