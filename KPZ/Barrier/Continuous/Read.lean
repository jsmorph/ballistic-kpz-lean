module

public import KPZ.Barrier.Continuous.Basic

@[expose] public section

namespace KPZ.Barrier.RealTime

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Intervals HeightMoments Set Real
noncomputable section

variable {t τ : ℝ≥0} {n : ℕ} {S U : Set ℤ} {ξ : Timeline} {ω : Sample n}
  {D : Box} {x y : ℤ} {p : List ℕ} {r s R : ℝ}

variable {a : ℕ → History}

structure Steps (D : Box) (ω : Sample n) (a : ℕ → History) : Prop where
  zero : a 0 = []
  step : ∀ i : Fin n, ∃ l, a (i.val+1) = a i.val ++ l ∧ l.Sublist (ω i D)

private theorem start_mem {l : History} (hp : Itinerary l x y p)
    (hy : y ∈ D) (hl : ∀ j ∈ l, j ∈ D) : x ∈ D := by
  induction hp with
  | nil => exact hy
  | skip _ _ ih => exact ih hy fun _ h => hl _ (List.mem_cons_of_mem _ h)
  | act => exact hl _ List.mem_cons_self

private theorem Steps.length (h : Steps D ω a) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ n) :
    (a i).length ≤ (a j).length := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih =>
    obtain ⟨l,he,_⟩ := h.step ⟨j,hj⟩
    change a (j+1) = a j ++ l at he
    exact (ih (Nat.le_of_succ_le hj)).trans (by rw [he,List.length_append]; omega)

private theorem Steps.record (h : Steps D ω a) (hc : Coherent ω)
    {m : ℕ} (hm : m ≤ n) (hp : Itinerary (a m) x y p) (hy : y ∈ D) :
    ∃ z : ℕ → ℤ, z 0 = x ∧ z m = y ∧ (∀ j ≤ m, z j ∈ D) ∧
      ∀ i : Fin n, i.val < m → ∃ k, Leg (ω i D) (z i.val) (z (i.val+1)) k ∧
        earned p (a (i.val+1)).length - earned p (a i.val).length = k := by
  induction m generalizing p y with
  | zero =>
    rw [h.zero] at hp
    cases hp
    exact ⟨fun _ => x,rfl,rfl,fun _ _ => hy,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ j ih =>
    obtain ⟨l,he,hl⟩ := h.step ⟨j,hm⟩
    change a (j+1) = a j ++ l at he
    rw [he] at hp
    obtain ⟨b,hb,ht⟩ := hp.split
    have hb' := start_mem ht hy (fun _ hz => in_view (hc _) (hl.subset hz))
    obtain ⟨z,hz,hj,hD,hr⟩ := ih (Nat.le_of_succ_le hm) hb hb'
    refine ⟨fun k => if k = j+1 then y else z k,by simpa,by simp,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · exact hy
      exact hD _ (by omega)
    intro i hi
    have hi' : i.val ≤ j := Nat.le_of_lt_succ hi
    dsimp only
    rw [ite_eq_right (by omega : i.val ≠ j+1)]
    rcases hi'.eq_or_lt with hij|hij
    · obtain ⟨w,hw,hy',hs⟩ := ht.path
      have hf : i = ⟨j,hm⟩ := Fin.ext hij
      subst i
      simp only [he,hj,↓reduceIte]
      refine ⟨_,(show Leg l b y (p.drop (a j).length).sum from
        ⟨w,hw,hy',hs.ge⟩).mono hl,?_⟩
      rw [earned_end hp,earned]
      have hu := congrArg List.sum (List.take_append_drop (a j).length p)
      rw [List.sum_append] at hu
      rw [← hu,Nat.cast_add,add_sub_cancel_left]
    rw [ite_eq_right (by omega : i.val+1 ≠ j+1)]
    obtain ⟨k,hk,hk'⟩ := hr i hij
    rw [earned,earned,List.take_take,List.take_take,
      min_eq_left (h.length hij (Nat.le_of_succ_le hm)),
      min_eq_left (h.length hi' (Nat.le_of_succ_le hm))] at hk'
    exact ⟨k,hk,hk'⟩

theorem Steps.read (h : Steps D ω a) (hc : Coherent ω)
    (hp : Itinerary (a n) x y p) (hx : x ∈ S) (hy : y ∈ U) (hd : y ∈ D)
    (hu : ∀ i j : ℕ, i ≤ j → j ≤ n →
      speed*((j:ℝ)-i) - (earned p (a j).length - earned p (a i).length) ≤ r) :
    Crossing D ω S U r := by
  obtain ⟨z,h₀,h₁,hD,hr⟩ := h.record hc le_rfl hp hd
  refine ⟨⟨z,fun i => speed*i - earned p (a i).length⟩,
    ⟨hD,?_⟩,by simpa only [h₀],by simpa only [h₁],?_⟩
  · intro i
    obtain ⟨k,hk,he⟩ := hr i i.isLt
    refine ⟨k,hk,?_⟩
    simp only [Nat.cast_add,Nat.cast_one]
    linarith only [he]
  intro i j _ hi hj
  change speed*j - earned p (a j).length - (speed*i - earned p (a i).length) ≤ _
  linarith only [hu i j hi hj]

def stop (t : ℝ≥0) (j : ℕ) := min (j:ℝ) t

theorem stop_cut (t : ℝ≥0) (j : ℕ) : stop t j ∈ cuts t := by
  rcases le_total (j:ℝ) t with he|he
  · simpa only [stop,min_eq_left he] using cut_nat j he
  simpa only [stop,min_eq_right he] using cut_end t

theorem unit_steps (hn : (n:ℝ) ≤ t+1) :
    ∀ᵐ ξ ∂process, ∀ D : Box, Steps D (rows n 1 ξ) (fun i => ξ (0,stop t i) D) := by
  have hs : ∀ᵐ ξ ∂process, ∀ i : Fin n,
      ξ (0,stop t (i.val+1)) = join (ξ (0,stop t i.val),ξ (i.val,stop t (i.val+1))) ∧
      ξ (i.val,↑(i.val+1:ℕ)) = join (ξ (i.val,stop t (i.val+1)),
        ξ (stop t (i.val+1),↑(i.val+1:ℕ))) := by
    apply ae_all_iff.mpr
    intro i
    have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    have hi' : (i.val:ℝ) ≤ t := by linarith
    have he : (i.val:ℝ) ≤ stop t (i.val+1) := le_min (by simp) hi'
    rw [show stop t i.val = (i.val:ℝ) from min_eq_left hi']
    exact (Intervals.concat (Nat.cast_nonneg i.val) he).and
      (Intervals.concat he (min_le_left _ _))
  filter_upwards [hs,inactive (le_refl 0)] with ξ he h₀ D
  refine ⟨by simp [stop,h₀,empty],?_⟩
  intro i
  refine ⟨ξ (i.val,stop t (i.val+1)) D,?_,?_⟩
  · rw [(he i).1]
    rfl
  simp only [rows,NNReal.coe_one,mul_one,(he i).2,join]
  exact List.sublist_append_left _ _

theorem to_grid (ht : (t:ℝ) ≤ n) (hn : (n:ℝ) ≤ t+1) (r : ℝ) (S U : Set ℤ) :
    ∀ᵐ ξ ∂process, PassageAt t S U ξ r → Passage (rows n 1 ξ) S U (r+speed) := by
  filter_upwards [unit_steps hn,(rows_law n zero_lt_one).quasiMeasurePreserving.ae
    (coherent_ae 1 n)] with ξ hs hc h
  obtain ⟨D,p,⟨x,hx,y,hy,hd,hp⟩,hu⟩ := h
  refine ⟨D,?_⟩
  refine (hs D).read (x := x) (y := y) (p := p) hc ?_ hx hy hd ?_
  · simpa only [stop,min_eq_right ht] using hp
  intro i j hij hj
  have hu' := hu _ (stop_cut t i) _ (stop_cut t j) (min_le_min_right _ (Nat.cast_le.mpr hij))
  have hj' : (j:ℝ) ≤ stop t j + 1 := by
    rw [stop,← min_add_add_right]
    exact le_min (by linarith) ((Nat.cast_le.mpr hj).trans hn)
  have hi' : stop t i ≤ (i:ℝ) := min_le_left _ _
  unfold ledger at hu'
  linarith only [hu',mul_le_mul_of_nonneg_left hj' speed_pos.le,
    mul_le_mul_of_nonneg_left hi' speed_pos.le]

theorem chance (ht : (t:ℝ) ≤ n) (hn : (n:ℝ) ≤ t+1) (r : ℝ) (S U : Set ℤ) :
    (grid 1 n).real {ω | ¬Passage ω S U (r+speed)} ≤
      process.real {ξ | ¬PassageAt t S U ξ r} := by
  change (grid 1 n).real {ω | Passage ω S U (r+speed)}ᶜ ≤ _
  rw [← (rows_law n zero_lt_one).measureReal_preimage
    (passage_measurable S U (r+speed)).compl.nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [to_grid ht hn r S U] with ξ h
  exact mt h

end

end KPZ.Barrier.RealTime
