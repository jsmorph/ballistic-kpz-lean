module

public import KPZ.Response.Experiment
public import KPZ.Response.Extended
public import KPZ.Response.MarkGenerator

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Marks Intervals

structure Prizes where
  indices : Finset ℤ
  nonempty : indices.Nonempty
  site : ℤ → ℤ
  reward : ℤ → ℝ

def Experiment.A (e : Experiment) : Prizes := ⟨e.indices,e.nonempty,e.site,e.reward⟩

def Experiment.B (e : Experiment) : Prizes :=
  ⟨{e.right},Finset.singleton_nonempty _,id,fun _ => 0⟩

def Experiment.Separated (e : Experiment) := ∀ i ∈ e.indices, e.site i < e.right

namespace Prizes

def free (J : Prizes) := pricedMax (flatLevel ∘ J.site) J.indices J.nonempty J.reward

def arrive (J : Prizes) (y : ℤ) (ω : Slice) : WithBot ℝ :=
  J.indices.sup fun i => extended (J.site i) y ω + ↑(J.reward i)

def through (J : Prizes) (y : ℤ) (p : Slices) : WithBot ℝ :=
  J.arrive y p.1 + ↑(flatLevel y p.2)

def Fits (J : Prizes) (c : ℕ) :=
  ∀ i ∈ J.indices, (J.site i).natAbs ≤ c ∧ |J.reward i| ≤ c

def Ordered (J K : Prizes) :=
  ∀ i ∈ J.indices, ∀ j ∈ K.indices, J.site i < K.site j

variable {J K : Prizes} {x y i : ℤ} {ω : Slice} {a : ℝ} {k c L : ℕ}

theorem fits_eventually (J : Prizes) : ∀ᶠ c : ℕ in atTop, J.Fits c := by
  apply (eventually_all_finite J.indices.finite_toSet).mpr
  intro i _
  exact (eventually_ge_atTop _).and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _))

@[fun_prop] theorem measurable_free (J : Prizes) : Measurable J.free :=
  pricedMax_measurable (fun _ => measurable_flatLevel _) J.nonempty _

@[fun_prop] theorem measurable_arrive (J : Prizes) (y : ℤ) : Measurable (J.arrive y) := by
  have he : J.arrive y =
      J.indices.sup' J.nonempty (fun i ω => extended (J.site i) y ω + ↑(J.reward i)) := by
    funext ω
    rw [arrive,Finset.sup'_apply,Finset.sup'_eq_sup]
  rw [he]
  exact Finset.measurable_sup' _ (fun i _ => (measurable_extended _ _).add measurable_const)

@[fun_prop] theorem measurable_through (J : Prizes) (y : ℤ) : Measurable (J.through y) := by
  unfold through
  exact ((J.measurable_arrive _).comp measurable_fst).add
    (measurable_bot_coe.comp ((measurable_flatLevel _).comp measurable_snd))

theorem le_free (hi : i ∈ J.indices) (ω : Slice) :
    flatLevel (J.site i) ω + J.reward i ≤ J.free ω :=
  Finset.le_sup' (fun i => flatLevel (J.site i) ω + J.reward i) hi

theorem free_attained (J : Prizes) (ω : Slice) :
    ∃ i ∈ J.indices, J.free ω = flatLevel (J.site i) ω + J.reward i :=
  Finset.exists_mem_eq_sup' J.nonempty _

theorem le_arrive (hi : i ∈ J.indices) (h : passageScore (J.site i) y ω = ↑k) :
    ↑((k:ℝ)+J.reward i) ≤ J.arrive y ω := by
  rw [WithBot.coe_add, ← extended_eq h]
  exact Finset.le_sup (f := fun i => extended (J.site i) y ω + ↑(J.reward i)) hi

theorem arrive_attained (h : J.arrive y ω = ↑a) :
    ∃ i ∈ J.indices, ∃ k : ℕ, passageScore (J.site i) y ω = ↑k ∧ (k:ℝ) + J.reward i = a := by
  obtain ⟨i,hi,he⟩ := J.indices.exists_mem_eq_sup J.nonempty
    (fun i => extended (J.site i) y ω + ↑(J.reward i))
  rw [arrive,he] at h
  cases hk : passageScore (J.site i) y ω using WithBot.recBotCoe with
  | bot => simp [extended_bot.mpr hk] at h
  | coe k =>
    rw [extended_eq hk,← WithBot.coe_add,WithBot.coe_eq_coe] at h
    exact ⟨i,hi,k,hk,h⟩

theorem Fits.support (hf : J.Fits c) (h : Tame L ω) (hy : J.arrive y ω ≠ ⊥) :
    y.natAbs ≤ 2*c + L := by
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hy
  obtain ⟨i,hi,k,hk,_⟩ := arrive_attained ha.symm
  have := (hf i hi).1
  have := h.score_bound hk
  omega

theorem Fits.bound (hf : J.Fits c) (h : Tame L ω) (hy : J.arrive y ω = ↑a) :
    -(c:ℝ) ≤ a ∧ a ≤ 2*(c:ℝ) + L := by
  obtain ⟨i,hi,k,hk,rfl⟩ := arrive_attained hy
  obtain ⟨hi',hr⟩ := hf _ hi
  have hkl : (k:ℝ) ≤ (c:ℝ) + L := by
    have := h.score_bound hk
    exact_mod_cast (show k ≤ c + L by omega)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hr
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]

theorem Fits.localize (hf : J.Fits c) (h : Tame L ω) (y : ℤ) {D : ℕ}
    (hD : 2*c + L ≤ D) :
    J.arrive y ω = J.arrive y (slab (ω (window 0 D))) := by
  apply Finset.sup_congr rfl
  intro i hi
  have := (hf _ hi).1
  rw [extended,h.score_local (x := J.site i) (D := D) (by omega)]
  rfl

theorem Ordered.planar (ho : J.Ordered K) (hc : Consistent ω)
    (hd : ∀ i, FiniteDepth ω i) (hxy : x ≤ y) :
    J.arrive y ω + K.arrive x ω ≤ J.arrive x ω + K.arrive y ω := by
  cases hx : K.arrive x ω using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    cases hy : J.arrive y ω using WithBot.recBotCoe with
    | bot => simp
    | coe b =>
      obtain ⟨i,hi,k,hk,rfl⟩ := arrive_attained hy
      obtain ⟨j,hj,l,hl,rfl⟩ := arrive_attained hx
      obtain ⟨u,v,hu,hv,he⟩ := Fields.passage_exchange hc hd (ho i hi j hj).le hxy hk hl
      apply le_trans _ (add_le_add (le_arrive hi hu) (le_arrive hj hv))
      rw [← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe]
      have : (k:ℝ)+l ≤ u+(v:ℝ) := by exact_mod_cast he
      linarith

end Prizes

namespace Experiment

theorem Separated.ordered {e : Experiment} (h : e.Separated) : e.A.Ordered e.B := by
  intro i hi j hj
  have : j = e.right := Finset.mem_singleton.mp hj
  exact this.symm ▸ h i hi

@[simp] theorem free_A (e : Experiment) : e.A.free = e.left := rfl

@[simp] theorem free_B (e : Experiment) : e.B.free = flatLevel e.right := by
  funext ω
  simp [B,Prizes.free,pricedMax]

@[simp] theorem arrive_B (e : Experiment) (y : ℤ) : e.B.arrive y = extended e.right y := by
  funext ω
  simp [B,Prizes.arrive]

end Experiment

end Response

end
end KPZ
