module

public import KPZ.ShortRows.Joint

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates Response.Coordinates.Band
namespace Layout

variable {ι : Type} (A : Layout)

def Connect (S : Set ℝ) (y : Input) :=
  ∀ j < A.K, ∀ c : ℝ, |c| ≤ A.D*A.W →
    ∀ x : ℤ, |(x:ℝ)-c| ≤ A.R+1 → ∀ p : Point, p.time ∈ S →
      A.front j ≤ p.time → p.time ≤ A.back j → |(p.site:ℝ)-c| ≤ A.R →
      Reach S A.box y ⟨A.cut j,x⟩ p (-A.L) ∧ Reach S A.box y p ⟨A.cut (j+1),x⟩ (-A.L)

variable {A} {S : Set ℝ} {y z : Input} {d : Data ι A.r A.D A.δ} {p q : Point}
    {i : ι} {j : ℕ} {g : ℝ}

theorem Connect.pass (h : A.Connect S y) (hz : A.Preserves S y z)
    (hj : j < A.K) (hp : A.Near d S i j p) :
    Reach S A.box z (A.endPt d i j) p (-A.L) ∧
    Reach S A.box z p (A.endPt d i (j+1)) (-A.L) := by
  have hc := h _ hj _ (A.pos_le d i hj.le)
  have hl := (A.begins j).le.trans hp.2.1
  have hr := hp.2.2.1.trans (A.ends j).le
  have hu := A.cut_mono (Nat.zero_le j)
  have hv := A.cut_mono hj
  have h₁ := (hc _ ((A.near_site d i j).trans (le_add_of_nonneg_left A.close.le))
    p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).1
  have hh : |(A.site d i (j+1):ℝ)-A.pos d i j| ≤ A.R+1 := by
    refine (abs_sub_le _ (A.pos d i (j+1)) _).trans ?_
    linarith only [A.near_site d i (j+1),A.line_next d i j]
  have h₂ := (hc _ hh p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).2
  exact ⟨hz hu (hr.trans hv) h₁,hz (hu.trans hl) hv h₂⟩

namespace Catalogue

variable (P : A.Catalogue)

def Forced (S : Set ℝ) (a : P.Entry) (z : Input) :=
  ∃ p q : Point, A.front a.1.val ≤ p.time ∧ q.time ≤ A.back a.1.val ∧
    p.site ∈ window a.2.1.val P.radius ∧ q.site ∈ window a.2.1.val P.radius ∧
    Reach S A.box z p q (A.bottom a.2.2 + 2*A.L)

def Cap (S : Set ℝ) (a : P.Entry) (z : Input) :=
  ∀ ⦃x t g⦄, x.time = A.cut a.1.val → t.time = A.cut (a.1.val+1) →
    Reach S A.box z x t g → g ≤ A.top a.2.2

structure Prepared (S : Set ℝ) (y : Input) (F : P.Entry → Input) : Prop where
  cuts : A.Cuts S
  old : Coarse.Sound S y
  control : A.Control S y
  connect : A.Connect S y
  regular : ∀ a, Regular (F a)
  outside : ∀ a, Set.EqOn y (F a) (P.region a)ᶜ
  increases : ∀ a, y ≤ F a
  forced : ∀ a, P.Forced S a (F a)
  bounds : ∀ a, P.Cap S a (F a)

variable {P} {F : P.Entry → Input} {σ : ℕ → Bool}

namespace Prepared

variable (h : P.Prepared S y F) (hw : P.Writes F (P.single d i σ) y z)
    (hz : Coarse.Sound S z)

include h hw hz

theorem preserves : A.Preserves S y z :=
  Preserves.of_below h.old.reg hz.reg (hw.below (fun _ _ => rfl) h.increases)

theorem isolated (hj : j < A.K) : A.Isolated d S y z i j := by
  refine ⟨h.cuts,h.old,hz,hj,h.control,
    fun _ hp => (h.connect.pass (h.preserves hw hz) hj hp).2,
    (hw.outer hj).1,(hw.outer hj).2,?_⟩
  intro a b f hf ha hb hn
  rcases hw.decision h.old.reg hz.reg hj hf ha hb with ho|⟨l,hl,he,x,hx,hv⟩
  · exact .inl ho
  right
  rw [← he,← hf.stop]
  exact near hl hx (dist_visit hn (visits.finish _ _) hv)

omit hz in
theorem panel_read (k : Fin A.K) (hp : A.cut k.val ≤ p.time) (hq : q.time ≤ A.cut (k.val+1)) :
    read z p.time q.time A.box =
      read (F (P.entry d i σ k)) p.time q.time A.box :=
  local_read fun m hm hn x _ => hw.panel h.outside k
    (q := (m,x)) ((Int.floor_mono hp).trans hm) (hn.trans_le (Int.ceil_mono hq))

private theorem forced_entry (r : P.Entry) (hr : r ∈ P.single d i σ) :
    Reach S A.box z (A.endPt d i r.1.val) (A.endPt d i (r.1.val+1)) (A.bottom r.2.2) := by
  obtain ⟨a,b,h₁,h₂,ha,hb,hg⟩ := h.forced r
  have ht := h.panel_read hw (p := a) (q := b) r.1 ((A.begins _).le.trans h₁)
    (h₂.trans (A.ends _).le)
  rw [← entry_eq hr] at ht
  have he := hg.copy (h.regular _) hz.reg ht.symm
  obtain ⟨w,hp,_⟩ := hg
  have hl : A.Near d S i r.1.val a :=
    ⟨hp.left,h₁,hp.order.trans h₂,near (y := a.site) hr ha (by simp)⟩
  have ht' : A.Near d S i r.1.val b :=
    ⟨hp.right,h₁.trans hp.order,h₂,near (y := b.site) hr hb (by simp)⟩
  have hv := h.preserves hw hz
  have hs := (h.connect.pass hv r.1.isLt hl).1
  have hf := (h.connect.pass hv r.1.isLt ht').2
  exact ((hs.concat he hz).concat hf hz).mono (by linarith only)

theorem panel (hj : j < A.K) : A.Panel d S z i j (σ j) := by
  let k : Fin A.K := ⟨j,hj⟩
  refine ⟨h.forced_entry hw hz _ (P.entry_mem d i σ k),?_,fun _ _ _ ha hb hg => (h.isolated hw hz hj).recover ha hb hg⟩
  intro a b g ha hb hg
  exact h.bounds (P.entry d i σ k) ha hb
    (hg.copy hz.reg (h.regular _) (h.panel_read hw (p := a) (q := b) k ha.ge hb.le))

end Prepared

theorem Prepared.choices {f : (ℕ → Bool) → Input} (h : P.Prepared S y F)
    (hw : ∀ σ, P.Writes F (P.single d i σ) y (f σ)) (hf : ∀ σ, Coarse.Sound S (f σ)) :
    A.Choices d S i f :=
  ⟨h.cuts,hf,fun σ _ hj => h.panel (hw σ) (hf σ) hj,
    fun σ τ _ hj hh => (hw σ).past (hw τ) hj hh⟩



/-- One plan works for all copies which share the original row on A.scope.
The remaining clocks of each copy need only satisfy the old gain bound. -/
theorem Prepared.plan (h : P.Prepared S y F) (d : Data ι A.r A.D A.δ)
    (hs : ∀ I, P.Compatible I → ∃ z, P.Writes F I y z ∧ Coarse.Sound S z) :
    ∃ I, P.Compatible I ∧ ∀ u v, Set.EqOn u y A.scope → Coarse.Sound S u → Coarse.Sound S v →
      A.Control S u → P.Writes F I u v →
      Outcome d S A.u (A.cut A.K) A.saving A.H A.e u v := by
  have hh (i : ι) (σ : ℕ → Bool) := hs _ (P.single_compatible d i σ)
  choose f hw hf using hh
  have ht (i : ι) := (h.choices (hw i) (hf i)).plan
  choose σ U hu using ht
  refine ⟨P.joint d σ,P.joint_compatible d σ,?_⟩
  intro u v he ho hn hc hv
  have h₁ := hv.copy (f := fun i => f i (σ i)) (fun i => hw i (σ i))
    he ho hn (fun i => hf i (σ i)) hc h.cuts h.increases
  refine h₁.outcome ?_ hu
  intro x hx
  exact h.connect.pass (h.preserves (hw _ _) (hf _ _)) x.valid
    ⟨hx,x.first,x.last,x.near⟩

end Catalogue
end Layout

end
end KPZ.ShortRows
