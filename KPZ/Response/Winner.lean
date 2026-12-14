module

public import KPZ.Response.LegalCut

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Intervals

namespace Prizes

def Wins (J : Prizes) (x : ℤ) (p : Slices) := J.through x p = ↑(J.free (join p))

def Last (J : Prizes) (x : ℤ) (p : Slices) :=
  J.Wins x p ∧ ∀ y, J.Wins y p → y ≤ x

variable {J K : Prizes} {x y : ℤ} {p : Slices}

theorem wins_measurable (J : Prizes) (x : ℤ) : MeasurableSet {p | J.Wins x p} :=
  measurableSet_eq_fun (J.measurable_through x)
    (measurable_bot_coe.comp (J.measurable_free.comp measurable_join))

theorem last_measurable (J : Prizes) (x : ℤ) : MeasurableSet {p | J.Last x p} := by
  simp only [Last,Set.ofPred_and,Set.ofPred_forall,imp_iff_or_not,Set.ofPred_or]
  exact (J.wins_measurable x).inter (MeasurableSet.iInter fun _ =>
    (MeasurableSet.const _).union (J.wins_measurable _).compl)

theorem through_le_free (J : Prizes) (h : Legal p) (y : ℤ) :
    J.through y p ≤ ↑(J.free (join p)) := by
  rw [through]
  cases he : J.arrive y p.1 using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    obtain ⟨i,hi,k,hk,rfl⟩ := arrive_attained he
    rw [← WithBot.coe_add,WithBot.coe_le_coe]
    apply le_trans _ (le_free hi _)
    have hh : (k:ℝ) + flatLevel y p.2 ≤ flatLevel (J.site i) (join p) := by
      unfold flatLevel
      exact_mod_cast h.seed_le hk
    linarith

theorem wins_iff (h : Legal p) :
    J.Wins y p ↔ ∃ i ∈ J.indices, ∃ k : ℕ,
      passageScore (J.site i) y p.1 = ↑k ∧
      (k:ℝ) + J.reward i + flatLevel y p.2 = J.free (join p) := by
  constructor
  · intro hw
    rw [Wins,through] at hw
    cases he : J.arrive y p.1 using WithBot.recBotCoe with
    | bot => simp [he] at hw
    | coe a =>
      obtain ⟨i,hi,k,hk,rfl⟩ := arrive_attained he
      rw [he,← WithBot.coe_add,WithBot.coe_eq_coe] at hw
      exact ⟨i,hi,k,hk,hw⟩
  · rintro ⟨i,hi,k,hk,he⟩
    apply le_antisymm (J.through_le_free h _)
    rw [← he,WithBot.coe_add]
    exact add_le_add_left (le_arrive hi hk) _

theorem wins_exists (J : Prizes) (h : Legal p) : ∃ y, J.Wins y p := by
  obtain ⟨i,hi,he⟩ := J.free_attained (join p)
  obtain ⟨y,k,hk,hg⟩ := h.seed_attained (J.site i)
  refine ⟨y,(wins_iff h).mpr ⟨i,hi,k,hk,?_⟩⟩
  rw [he,flatLevel,flatLevel,hg,Nat.cast_add]
  ring

theorem arrive_finite (J : Prizes) {ω : Slice} (hd : ∀ i, FiniteDepth ω i) :
    {y | J.arrive y ω ≠ ⊥}.Finite := by
  choose n hn using fun i => score_support (hd (J.site i))
  apply (J.indices.biUnion (fun i => window (J.site i) (n i))).finite_toSet.subset
  intro y hy
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hy
  obtain ⟨i,hi,k,hk,_⟩ := arrive_attained ha.symm
  exact Finset.mem_biUnion.mpr ⟨i,hi,mem_window.mpr
    ((Nat.le_add_right _ _).trans (hn _ _ _ hk))⟩

theorem Wins.reached (h : J.Wins y p) : J.arrive y p.1 ≠ ⊥ := by
  intro hn
  simp [Wins,through,hn] at h

theorem last_exists (J : Prizes) (h : Legal p) : ∃ y, J.Last y p := by
  let S := {y | J.Wins y p}
  have hS : S.Nonempty := J.wins_exists h
  have hf : S.Finite := (J.arrive_finite h.left).subset fun _ hw => Wins.reached hw
  exact ⟨sSup S,hS.csSup_mem hf,fun _ hw => le_csSup hf.bddAbove hw⟩

theorem Last.unique (h : J.Last x p) (g : J.Last y p) : x = y :=
  le_antisymm (g.2 _ h.1) (h.2 _ g.1)

theorem Last.strict (h : J.Last x p) (hp : Legal p) (hxy : x < y) :
    J.through y p < ↑(J.free (join p)) :=
  lt_of_le_of_ne (J.through_le_free hp _) (fun hw => hxy.not_ge (h.2 _ hw))

theorem Last.mono (h : J.Last x p) (g : K.Last y p)
    (hp : Legal p) (ho : J.Ordered K) : x ≤ y := by
  by_contra! hy
  have hm : J.through x p + K.through y p ≤ J.through y p + K.through x p := by
    simp only [through]
    rw [add_add_add_comm,add_add_add_comm (J.arrive y p.1),add_comm (↑(flatLevel y p.2) : WithBot ℝ)]
    exact add_le_add_left (ho.planar hp.first hp.left hy.le) _
  have hl := g.strict hp hy
  have he : J.through y p + K.through x p <
      ↑(J.free (join p)) + (↑(K.free (join p)) : WithBot ℝ) :=
    lt_of_le_of_lt (add_le_add_left (J.through_le_free hp y) _)
      (WithBot.add_lt_add_left WithBot.coe_ne_bot hl)
  rw [show J.through x p = _ from h.1,show K.through y p = _ from g.1] at hm
  exact he.not_ge hm

variable {c L : ℕ} {ω : Slice}

theorem Fits.free_local (hf : J.Fits c) (h : Tame L ω) {D : ℕ} (hD : 2*c + L ≤ D) :
    J.free ω = J.free (slab (ω (window 0 D))) := by
  apply Finset.sup'_congr J.nonempty rfl
  intro i hi
  have := (hf _ hi).1
  simp only [Function.comp_apply,flatLevel,
    h.seed_local (x := J.site i) (D := D) (by omega)]

theorem Fits.last_local (hf : J.Fits c) (h : Tame L ω) (hp : Split ω p) (x : ℤ)
    {D : ℕ} (hD : 4*c + 3*L ≤ D) :
    J.Last x p ↔ J.Last x (slab (p.1 (window 0 D)),slab (p.2 (window 0 D))) := by
  let B := window 0 D
  obtain ⟨h₁,h₂⟩ := h.split hp
  have he (y : ℤ) : J.through y p = J.through y (slab (p.1 B),slab (p.2 B)) := by
    simp only [through,← hf.localize h₁ y (D := D) (by omega),B]
    by_cases hy : J.arrive y p.1 = ⊥
    · simp [hy]
    · have := hf.support h₁ hy
      rw [flatLevel, h₂.seed_local (x := y) (D := D) (by omega)]
      rfl
  have hj : join (slab (p.1 B),slab (p.2 B)) = slab (ω B) := by
    rw [← slab_append,← hp.eq]
    rfl
  simp only [Last,Wins,he, hp.eq,hj, ← hf.free_local h (D := D) (by omega),B]

theorem Wins.initial (h : J.Wins x (empty,ω)) (hc : Consistent ω)
    (hd : ∀ i, FiniteDepth ω i) : ∃ i ∈ J.indices, J.site i = x := by
  obtain ⟨i,hi,_,hk,_⟩ := (wins_iff (Legal.initial hc hd)).mp h
  exact ⟨i,hi,(empty_score hk).1⟩

theorem wins_final (hc : Consistent ω) (hd : ∀ i, FiniteDepth ω i) :
    J.Wins x (ω,empty) ↔ ∃ i ∈ J.indices,
      flatLevel (J.site i) ω + J.reward i = J.free ω ∧ FreeEnd (J.site i) x ω := by
  rw [wins_iff (Legal.final hc hd)]
  simp only [flatLevel,seed_empty,Nat.cast_zero,add_zero,join_empty]
  constructor
  · rintro ⟨i,hi,k,hk,he⟩
    have hu := (passageScore_eq.mp hk).le_seed (hd _)
    have hl := le_free hi ω
    unfold flatLevel at hl
    have he' : (k:ℝ) = seed (J.site i) ω :=
      le_antisymm (by exact_mod_cast hu) (by linarith)
    have hk' : k = seed (J.site i) ω := by exact_mod_cast he'
    exact ⟨i,hi,he' ▸ he, show passageScore (J.site i) x ω = ↑(seed (J.site i) ω) from hk' ▸ hk⟩
  · rintro ⟨i,hi,he,hk⟩
    exact ⟨i,hi,_,hk,he⟩

end Prizes

end Response

end
end KPZ
