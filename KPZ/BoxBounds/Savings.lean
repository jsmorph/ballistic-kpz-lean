module

public import KPZ.BoxBounds.Maximum

@[expose] public section

namespace KPZ.BoxBounds

open MeasureTheory Filter Topology Real
open scoped NNReal ENNReal
open ClockPath Intervals HeightMoments Barrier Barrier.RealTime
noncomputable section

variable {n : ℕ} {a b c s u v : ℝ} {x y : ℤ} {w : ℝ → Slice} {B : Box}


open PressureBlocks Comparison.Endpoint

variable {A D T r m L : ℝ} {S U : Set ℤ}

def finds (s d : ℝ) (S U : Set ℤ) (L : ℝ) :=
  {ξ : Timeline | ∃ x ∈ S, ∃ y ∈ U, ∃ a b : ℝ, s ≤ a ∧ a ≤ b ∧ b ≤ s+d ∧
    ∃ (B : Box) (k : ℕ), Leg (read (clocksAt ξ) a b B) x y k ∧ speed*(b-a)-k < L}

theorem slab_read (hw : Regular w) (s : ℝ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) (D : Box) :
    slab i j (blocks w s n) D = read w (s+i) (s+j) D := by
  induction j,hij using Nat.le_induction with
  | base => rw [slab_zero,read_same]; rfl
  | succ j hij ih =>
    rw [slab_succ hij hj, ih (by omega),read_append hw
      (add_le_add_right (Nat.cast_le.mpr hij) s)
      (add_le_add_right (Nat.cast_le.mpr (Nat.le_succ _)) s)]
    simp [blocks,rows,timeline]

theorem found_link (hs : 0 ≤ s) (hn : r ≤ n) (hL : L + 2*speed ≤ m) (S U : Set ℤ) :
    process.real (finds s r S U L) ≤
      (grid 1 n).real (link (block 0 n S) (block 0 n U) m) := by
  have hp := blocks_law hs n
  refine le_trans (b := process.real ((fun ξ => blocks (clocksAt ξ) s n) ⁻¹'
    (link (block 0 n S) (block 0 n U) m))) ?_
    (ENNReal.toReal_mono (measure_ne_top _ _) (hp.measure_preimage_le _))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [regular_history] with ξ hξ h
  obtain ⟨x,hx,y,hy,a,b,ha,hab,hb,B,k,hk,he⟩ := h
  let i := ⌊a-s⌋₊
  let j := ⌈b-s⌉₊
  have hi : s+i ≤ a := by linarith only [Nat.floor_le (sub_nonneg.mpr ha)]
  have hj : b ≤ s+j := by linarith only [Nat.le_ceil (b-s)]
  have hij : i ≤ j := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hi,hab,hj])
  have hjn : j ≤ n := Nat.ceil_le.mpr (by linarith only [hb,hn])
  refine ⟨(i,x),⟨⟨Nat.zero_le _,by simpa using hij.trans hjn⟩,hx⟩,
    (j,y),⟨⟨Nat.zero_le _,by simpa⟩,hy⟩,hij,B,k,?_,?_⟩
  · change Leg (slab i j (blocks (clocksAt ξ) s n) B) x y k
    rw [slab_read (w := clocksAt ξ) hξ _ hij hjn]
    exact hk.mono (read_sublist hξ hi hab hj B)
  change speed*((↑(j-i:ℕ):ℝ≥0):ℝ)-k < m
  rw [NNReal.coe_natCast,Nat.cast_sub hij]
  have hd : (j:ℝ)-i ≤ b-a+2 := by
    linarith only [Nat.lt_floor_add_one (a-s),Nat.ceil_lt_add_one (sub_nonneg.mpr (ha.trans hab))]
  linarith only [he,hL,mul_le_mul_of_nonneg_left hd speed_pos.le]

theorem saving (D : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A r m s : ℝ), Scale A r m → 0 ≤ s →
      ∀ B : Box, (B.card:ℝ) ≤ D*r → ∀ U : Set ℤ, ∀ u : ℝ, 1 ≤ u →
        process.real (finds s (T*r) B U (-(C*u*m))) ≤ C*exp (-u) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (saves 1)
  let V := T+2+N
  let C := max D (V+2*speed)
  have hv := speed_pos
  have hV : 1 ≤ V := by unfold V; linarith
  have hC : V + 2*speed ≤ C := le_max_right _ _
  refine ⟨C,by linarith,?_⟩
  intro A r m s hm hs B hB U u hu
  have hr := hm.base
  have hu' := zero_lt_one.trans_le hu
  have hm' := hm.one
  have hr' := zero_lt_one.trans_le hr
  let n := ⌈(T+1)*r⌉₊ + N
  have ht : (T+1)*r ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hn : r ≤ n := (le_mul_of_one_le_left hr'.le (by linarith : 1 ≤ T+1)).trans ht
  have hn' : (n:ℝ) ≤ V*r := by
    rw [show n=⌈(T+1)*r⌉₊+N from rfl,Nat.cast_add]
    unfold V
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (T+1)*r),hr,
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) N)]
  have hh : (n:ℝ)^(45/100:ℝ) ≤ V*m := by
    refine (rpow_le_rpow (Nat.cast_nonneg _) hn' (by norm_num : (0:ℝ) ≤ 45/100)).trans ?_
    rw [mul_rpow (by linarith) hr'.le]
    exact mul_le_mul (rpow_le_self_of_one_le hV (by norm_num)) hm.lower (by positivity)
      (by linarith)
  have hl : -(C*u*m) + 2*speed ≤ -(u*(n:ℝ)^(45/100:ℝ)) := by
    have hk := one_le_mul_of_one_le_of_one_le hu hm'
    linarith only [mul_le_mul_of_nonneg_left hk hv.le,
      mul_le_mul_of_nonneg_right hC (zero_le_one.trans hk),mul_le_mul_of_nonneg_left hh hu'.le]
  have hn'' := hr'.trans_le hn
  have hf (x : ℤ) (_ : x ∈ B) :
      Except process (exp (-u)/n) (fun ξ => ξ ∉ finds s (T*r) {x} U (-(C*u*m))) := by
    simp only [Comparison.Endpoint.Except,not_not,Set.ofPred_mem_eq]
    refine (found_link hs (by linarith : T*r ≤ n) hl _ _).trans ((le_div_iff₀' hn'').mpr ?_)
    simpa using hN n (Nat.le_add_left _ _) {x} U (Or.inl ⟨_,rfl⟩) u hu
  refine le_trans ?_ (((Drift.all_except hf).mono (d := C*exp (-u)) ?_))
  · apply measureReal_mono _ (measure_ne_top _ _)
    rintro ξ ⟨x,hx,y,hy,h⟩ hall
    exact hall x hx ⟨x,rfl,y,hy,h⟩
  rw [← mul_div_assoc,div_le_iff₀ hn'',mul_right_comm C]
  have hm : D*r ≤ C*n := mul_le_mul (le_max_left _ _) hn hr'.le (by linarith)
  exact mul_le_mul_of_nonneg_right (hB.trans hm) (exp_pos _).le

end

end KPZ.BoxBounds
