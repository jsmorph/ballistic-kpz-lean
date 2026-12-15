module

public import KPZ.FreeWindow.Trajectory

@[expose] public section

namespace KPZ.FreeWindow

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section

open Intervals ClockPath BoxBounds Records

variable {b m R ε A c a d e f u v q K p : ℝ} {D B : Box} {w : ℝ → Slice}
  {i j : ℤ} {s n k k₀ L : ℕ} {r : History} {π : ℝ → ℤ} {g : ℝ → ℕ}

theorem short (hw : Regular w) (hb : |b| < 1) (hK : 100 ≤ K)
    (hs : 1 ≤ s) (hn : n ≤ 2*s) : Confined b K s n w := by
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hn' : (n:ℝ) ≤ 2*s := by exact_mod_cast hn
  refine ⟨0,_,stationary hw n,?_,?_⟩
  · intro u hu
    simp only [site,stays_end,Int.cast_zero,sub_zero,zero_add,zero_sub,abs_neg,abs_mul]
    rw [abs_of_nonneg hu.1]
    linarith only [hn',hs',hu.2,mul_le_mul_of_nonneg_right hb.le hu.1]
  have hp := (profile_upper hb.le).trans speed_le_nine
  apply lt_of_lt_of_le _ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg s),hs',hn']

theorem short_chance (hb : |b| < 1) (hK : 100 ≤ K)
    (hs : 1 ≤ s) (hn : n ≤ 2*s) : chance b K s n = 1 := by
  unfold chance
  exact (measureReal_congr (t := Set.univ) (regular_history.mono fun ξ hw =>
    iff_of_true (short hw hb hK hs hn) (Set.mem_univ _))).trans probReal_univ

def full (hd : 0 ≤ d) (hn : d ≤ n) (hn' : (n:ℝ) < d+1) : Rounding 0 0 d n where
  left := 0
  right := n
  time l := min d l
  mono := fun _ _ h => min_le_min le_rfl (Nat.cast_le.mpr h)
  order := Nat.zero_le _
  within := le_rfl
  start := by simp [hd]
  finish := min_eq_left hn
  lower l _ hl := by
    have h : (l:ℝ)+1 ≤ n := by exact_mod_cast hl
    rw [zero_add]
    exact le_min (by linarith) le_rfl
  upper _ _ _ := by simp
  origin := by simp
  excess := by simp;constructor <;> linarith

theorem full_cross (hw : Regular w) (ht : Simple w) (hb : |b| < 1) (hr : R+2 ≤ A)
    (hB : Covers B c b A n) (hd : 0 ≤ d) (hn : d ≤ n) (hn' : (n:ℝ) < d+1)
    {P : ℝ → List Move} (hp : Trajectory w 0 d i P) (hx : OnStrip b c 0 R 0 d (site i P)) :
    Cross c b A (slices (blocks w 0 n) B) i (site i P d) (gain P d) := by
  have h₀ := join_cells hw ht hb hp.allowed hx hr hB hd (full hd hn hn')
    (Nat.zero_le n) le_rfl
  have he : gain P 0 = 0 := by rw [gain,hp.start];rfl
  have hi : site i P 0 = i := by rw [site,hp.start];rfl
  simpa only [full,min_eq_left hn,he,hi,Nat.sub_zero,Nat.cast_zero,mul_zero,add_zero,
    cut,List.drop_zero,List.take_of_length_le (slices_length (blocks w 0 n) B).le] using h₀

theorem to_grid (hw : Regular w) (ht : Simple w) (hb : |b| < 1) (hK : 0 ≤ K)
    (hs : 1 ≤ s) (hB : Covers B 0 b (8*((2*s:ℕ):ℝ)) n)
    (h : Confined b K s n w) : RareTest b K (2*s:ℕ) (slices (blocks w 0 n) B) := by
  obtain ⟨i,P,hp,hx,hu⟩ := h
  have hr : 8*(s:ℝ)+2 ≤ 8*((2*s:ℕ):ℝ) := by
    push_cast
    linarith [(show 1 ≤ (s:ℝ) by exact_mod_cast hs)]
  have h₀ := full_cross hw ht hb hr hB (Nat.cast_nonneg n) le_rfl (by linarith) hp hx
  refine ⟨_,_,_,h₀,?_⟩
  rw [slices_length,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hu,mul_nonneg hK (Nat.cast_nonneg s)]

theorem chance_le (hb : |b| < 1) (hK : 0 ≤ K) (hs : 1 ≤ s) (n : ℕ) :
    chance b K s n ≤ crossingChance b K (2*s) n := by
  obtain ⟨B,hB⟩ := (eventually_covers 0 b (8*((2*s:ℕ):ℝ)) n).exists
  rw [crossingChance_eq hB]
  apply le_trans _ (ENNReal.toReal_mono (measure_ne_top _ _)
    ((blocks_law le_rfl n).measure_preimage_le _))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [regular_history,simple_ae history exact_history regular_history] with ξ hw ht
  exact to_grid hw ht hb hK hs hB

end
end KPZ.FreeWindow
