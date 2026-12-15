module

public import KPZ.FreeWindow.Join
public import KPZ.Short.Assembly

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

open Response HeightMoments

variable {P : ℝ → List Move} {l : List Move} {z H : ℝ}

open Comparison.Endpoint

variable {M J : ℕ} {δ C : ℝ}

theorem follows_box (hw : Regular w) (had : a ≤ d) (hp : Path (read w a d B) i l)
    (he : endpoint i l ∈ B) (hB : ∀ u ∈ Icc a d, B ⊆ band (c+b*u) R) :
    Follows w b c R a d i l := by
  have hc := BoxBounds.consistent hw had
  have hi := word_inside hp (fun _ hx => Barrier.in_view hc hx) he
  refine (follows_iff hw had).mpr ⟨hi.segment hc hp,?_⟩
  rintro u ⟨ha,hd⟩
  rw [read_append hw ha hd] at hp
  obtain ⟨x,y,hh,hx,_⟩ := hp.split
  rw [hh] at hi
  have h₀ := BoxBounds.consistent hw ha
  exact ⟨x,y,hh,(word_inside hx (fun _ hy => Barrier.in_view h₀ hy) hi.cut).segment h₀ hx,
    mem_band.mp (hB u ⟨ha,hd⟩ hi.cut)⟩

theorem near (hb : |b| < 1) (hs : 1 ≤ (s:ℝ)) (hm : 2*(M:ℝ) ≤ s)
    (hu : u ∈ Icc a (a+M)) :
    KPZ.window ⌊b*a⌋ (10*M) ⊆ band (0+b*u) (8*s) := by
  intro x hx
  rw [mem_window,← Nat.cast_le (α := ℝ),cast_abs_int,Int.cast_sub] at hx
  have hd : |b*(u-a)| ≤ (M:ℝ) := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hu.1) hb.le).trans (by linarith [hu.2])
  push_cast at hx
  rw [mem_band,abs_le]
  constructor <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2,(abs_le.mp hx).1,(abs_le.mp hx).2,
    Int.floor_le (b*a),Int.lt_floor_add_one (b*a)]

theorem next_site (hb : |b| < 1) (hm : 0 < M) (a : ℝ) :
    ⌊b*a+b*M⌋ ∈ KPZ.window ⌊b*a⌋ (10*M) := by
  have hx : |b*M| ≤ (M:ℝ) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg M : (0:ℝ) ≤ M)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg M) hb.le
  rw [mem_window,← Nat.cast_le (α := ℝ),cast_abs_int,Int.cast_sub,abs_le]
  push_cast
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hm
  constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,Int.floor_le (b*a),
    Int.lt_floor_add_one (b*a),Int.floor_le (b*a+b*M),Int.lt_floor_add_one (b*a+b*M)]

theorem piece (hw : Regular w) (hb : |b| < 1) (hs : 1 ≤ (s:ℝ))
    (hm : 2*(M:ℝ) ≤ s) (hm' : 0 < M)
    (h : Short.part b ε (b*a) M (read w a (a+M) (KPZ.window ⌊b*a⌋ (10*M)))) :
    ∃ l, Follows w b 0 (8*s) a (a+M) ⌊b*a⌋ l ∧
      endpoint ⌊b*a⌋ l = ⌊b*(a+M)⌋ ∧ (profile b-ε)*M ≤ score l := by
  obtain ⟨k,⟨l,hl,he,hk⟩,h₀⟩ := h
  exact ⟨l,follows_box hw (by simp) hl (by rw [he]; exact next_site hb hm' a)
    (fun _ => near hb hs hm),by rw [mul_add]; exact he,h₀.trans (Nat.cast_le.mpr hk)⟩

def Reached (w : ℝ → Slice) (b ε a : ℝ) (s M n : ℕ) :=
  ∃ l, Follows w b 0 (8*s) a (a+n) ⌊b*a⌋ l ∧ (profile b-ε)*n-9*M ≤ score l

theorem wait (hw : Regular w) (hb : |b| < 1) (hs : 1 ≤ (s:ℝ)) (he : 0 ≤ ε)
    (hm : 2*(M:ℝ) ≤ s) (hn : n ≤ M) (a : ℝ) : Reached w b ε a s M n := by
  obtain ⟨l,hl,hx,_⟩ := Leg.wait (read w a (a+n) (KPZ.window ⌊b*a⌋ (10*M))) ⌊b*a⌋
  refine ⟨l,follows_box hw (by simp) hl (by simp [hx])
    (fun _ hu => near hb hs hm ⟨hu.1,hu.2.trans (by gcongr)⟩),?_⟩
  have hp : profile b - ε ≤ 9 := by linarith [profile_upper hb.le,speed_le_nine]
  exact le_trans (sub_nonpos.mpr ((mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n)).trans
    (by gcongr))) (Nat.cast_nonneg _)

end
end KPZ.FreeWindow
