module

public import KPZ.ShortRows.Local

@[expose] public section

namespace KPZ.ShortRows

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Response Response.Coordinates Response.Coordinates.Band
open scoped Classical

namespace Layout

variable {ι : Type} (A : Layout)

def rows : Set Tile := {q | ⌊A.cut 0⌋ ≤ q.1 ∧ q.1 < ⌈A.cut A.K⌉}
def scope := rectangle (A.cut 0) (A.cut A.K) A.box

structure Catalogue where
  centers : Box
  radius : ℕ
  cover : ∀ x : ℝ, |x| ≤ A.D*A.W → ∃ c ∈ centers, |(c:ℝ)-x| + radius + 1 ≤ A.R
  fits : ∀ c ∈ centers, window c radius ⊆ A.box
  front : ∀ j, ⌊A.front j⌋ = ⌈A.front j⌉
  back : ∀ j, ⌊A.back j⌋ = ⌈A.back j⌉

variable {A}

namespace Catalogue
variable (P : A.Catalogue)

abbrev Entry := Fin A.K × ↥P.centers × Bool

def region (a : P.Entry) :=
  rectangle (A.front a.1.val) (A.back a.1.val) (window a.2.1.val P.radius)

def Compatible (I : Finset P.Entry) :=
  ∀ ⦃a⦄, a ∈ I → ∀ ⦃b⦄, b ∈ I → ∀ ⦃q⦄, q ∈ P.region a → q ∈ P.region b → a = b

variable {P} {q : Tile} {a b : P.Entry} {j : ℕ}

theorem region_scope (a : P.Entry) : P.region a ⊆ A.scope :=
  subrect ((A.cut_mono (Nat.zero_le _)).trans (A.begins _).le)
    ((A.ends _).le.trans (A.cut_mono a.1.isLt)) (P.fits _ a.2.1.property)

theorem in_rows (h : q ∈ P.region a) : q ∈ A.rows := by
  obtain ⟨h₁,h₂,_⟩ := region_scope a h
  exact ⟨h₁,h₂⟩

theorem later (h : q ∈ P.region a) (hj : j ≤ a.1.val) : ⌈A.cut j⌉ ≤ q.1 :=
  (Int.ceil_mono ((A.cut_mono hj).trans (A.begins _).le)).trans
    ((P.front _).symm.le.trans h.1)

theorem earlier (h : q ∈ P.region a) (hj : a.1.val < j) : q.1 < ⌊A.cut j⌋ :=
  h.2.1.trans_le ((P.back _).symm.le.trans
    (Int.floor_mono ((A.ends _).le.trans (A.cut_mono hj))))

theorem in_panel (h : q ∈ P.region a) (hl : ⌊A.cut j⌋ ≤ q.1)
    (hr : q.1 < ⌈A.cut (j+1)⌉) : a.1.val = j := by
  rcases lt_trichotomy a.1.val j with he|he|he
  · exact (hl.not_gt (earlier h he)).elim
  · exact he
  · exact (hr.not_ge (later h he)).elim

theorem before (h : q ∈ P.region a) (hl : ⌊A.cut j⌋ ≤ q.1)
    (hr : q.1 < ⌈A.front j⌉) : False := by
  rcases lt_or_ge a.1.val j with he|he
  · exact hl.not_gt (earlier h he)
  exact hr.not_ge ((P.front j).symm.le.trans
    ((Int.floor_mono (show A.front j ≤ A.front a.1.val by
      unfold Layout.front; linarith only [A.cut_mono he])).trans h.1))

theorem after (h : q ∈ P.region a) (hl : ⌊A.back j⌋ ≤ q.1)
    (hr : q.1 < ⌈A.cut (j+1)⌉) : False := by
  rcases lt_or_ge j a.1.val with he|he
  · exact hr.not_ge (later h he)
  exact hl.not_gt (h.2.1.trans_le ((P.back _).symm.le.trans
    (Int.floor_mono (show A.back a.1.val ≤ A.back j by
      unfold Layout.back; linarith only [A.cut_mono he]))))

theorem same_panel (ha : q ∈ P.region a) (hb : q ∈ P.region b) : a.1 = b.1 :=
  Fin.ext (in_panel ha ((Int.floor_mono (A.begins _).le).trans hb.1)
    (hb.2.1.trans_le (Int.ceil_mono (A.ends _).le)))

variable (P) (d : Data ι A.r A.D A.δ)

def center (i : ι) (j : Fin A.K) : ↥P.centers :=
  let h := P.cover _ (A.pos_le d i j.isLt.le)
  ⟨h.choose,h.choose_spec.1⟩

def entry (i : ι) (σ : ℕ → Bool) (j : Fin A.K) : P.Entry :=
  (j,P.center d i j,σ j)

def single (i : ι) (σ : ℕ → Bool) : Finset P.Entry :=
  Finset.univ.image (P.entry d i σ)

def joint (σ : ι → ℕ → Bool) : Finset P.Entry :=
  Finset.univ.filter fun a => ∃ i, a ∈ P.single d i (σ i)

variable {P d} {i l : ι} {σ τ : ℕ → Bool}

theorem entry_mem (P : A.Catalogue) (d : Data ι A.r A.D A.δ) (i : ι) (σ : ℕ → Bool)
    (j : Fin A.K) : P.entry d i σ j ∈ P.single d i σ :=
  Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

theorem entry_eq (h : a ∈ P.single d i σ) : a = P.entry d i σ a.1 := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  rfl

theorem joint_mem {s : ι → ℕ → Bool} : a ∈ P.joint d s ↔ ∃ i, a ∈ P.single d i (s i) := by
  simp [joint]

theorem center_near (P : A.Catalogue) (d : Data ι A.r A.D A.δ) (i : ι) (j : Fin A.K) :
    |((P.center d i j).val:ℝ) - A.pos d i j| + P.radius + 1 ≤ A.R :=
  (P.cover _ (A.pos_le d i j.isLt.le)).choose_spec.2

theorem near {x y : ℤ} (h : a ∈ P.single d i σ)
    (hx : x ∈ window a.2.1.val P.radius) (hy : |(y:ℝ)-x| ≤ 1) :
    |(y:ℝ) - A.pos d i a.1.val| ≤ A.R := by
  have hp : |(x:ℝ)-a.2.1.val| ≤ P.radius := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (mem_window.mp hx)
  have he : a.2.1 = P.center d i a.1 := congrArg (fun t : P.Entry => t.2.1) (entry_eq h)
  rw [he] at hp
  have hc := P.center_near d i a.1
  linarith only [abs_sub_le (y:ℝ) x (A.pos d i a.1.val),
    abs_sub_le (x:ℝ) (P.center d i a.1).val (A.pos d i a.1.val),hc,hy,hp]

theorem separate {x : ℤ} (hb : b ∈ P.single d l τ)
    (he : a.1 = b.1) (hx : |(x:ℝ)-A.pos d i a.1.val| ≤ A.R)
    (hy : x ∈ window b.2.1.val P.radius) : i = l := by
  by_contra hn
  have hd := A.separated d hn a.1.isLt.le
  have hr := near hb hy (y := x) (by simp)
  rw [← he] at hr
  linarith! only [abs_sub_le (A.pos d i a.1.val) x (A.pos d l a.1.val),
    abs_sub_comm (x:ℝ) (A.pos d i a.1.val),hx,hr,hd,A.small,
    mul_le_mul_of_nonneg_right A.fine A.W_pos.le,A.close]

theorem single_compatible (P : A.Catalogue) (d : Data ι A.r A.D A.δ) (i : ι)
    (σ : ℕ → Bool) : P.Compatible (P.single d i σ) := by
  intro a ha b hb q h₁ h₂
  exact (entry_eq ha).trans (by rw [same_panel h₁ h₂]; exact (entry_eq hb).symm)

theorem joint_compatible (P : A.Catalogue) (d : Data ι A.r A.D A.δ) (s : ι → ℕ → Bool) :
    P.Compatible (P.joint d s) := by
  intro a ha b hb q h₁ h₂
  obtain ⟨i,hi⟩ := joint_mem.mp ha
  obtain ⟨l,hl⟩ := joint_mem.mp hb
  obtain rfl := separate hl (same_panel h₁ h₂)
    (near hi h₁.2.2 (y := q.2) (by simp)) h₂.2.2
  exact P.single_compatible d i _ hi hl h₁ h₂

end Catalogue
end Layout

end
end KPZ.ShortRows
