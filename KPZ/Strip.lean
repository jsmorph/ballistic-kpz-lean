module

public import KPZ.Window

@[expose] public section

namespace KPZ

noncomputable section

def band (c R : ℝ) : Box := Finset.Icc ⌈c-R⌉ ⌊c+R⌋

@[simp] theorem mem_band {x : ℤ} {c R : ℝ} : x ∈ band c R ↔ |(x : ℝ) - c| ≤ R := by
  rw [band, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

theorem card_band (c : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ((band c R).card : ℝ) ≤ 2*R+1 := by
  rw [band, Int.card_Icc]
  by_cases h : 0 ≤ ⌊c+R⌋ + 1 - ⌈c-R⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    push_cast
    linarith [Int.floor_le (c+R),Int.le_ceil (c-R)]
  · rw [Int.toNat_of_nonpos (le_of_not_ge h), Nat.cast_zero]
    linarith

theorem band_subset {c d R S : ℝ} (h : |c-d| + R ≤ S) : band c R ⊆ band d S := by
  intro i hi
  rw [mem_band] at *
  linarith [abs_sub_le (i : ℝ) c d]

theorem disjoint_band {c d R S : ℝ} (h : R + S < |c-d|) :
    Disjoint (band c R) (band d S) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rw [mem_band] at hi hj
  linarith [abs_sub_le c (i : ℝ) d,abs_sub_comm c (i : ℝ)]

def tube (c d R : ℝ) : List History → History
  | [] => []
  | r::rs => restrict (band c R) r ++ tube (c+d) d R rs

@[simp] theorem tube_nil (c d R : ℝ) : tube c d R [] = [] := rfl

theorem tube_cons (c d R : ℝ) (r : History) (rs : List History) :
    tube c d R (r::rs) = restrict (band c R) r ++ tube (c+d) d R rs := rfl

theorem tube_append (c d R : ℝ) (rs us : List History) :
    tube c d R (rs ++ us) = tube c d R rs ++ tube (c+d*rs.length) d R us := by
  induction rs generalizing c with
  | nil => simp
  | cons r rs ih =>
    rw [List.cons_append,tube_cons,ih,tube_cons,List.append_assoc,List.length_cons]
    push_cast
    rw [show c+d+d*rs.length = c+d*((rs.length:ℝ)+1) by ring]

theorem tube_sublist (c d R : ℝ) (rs : List History) : (tube c d R rs).Sublist rs.flatten := by
  induction rs generalizing c with
  | nil => exact .slnil
  | cons r rs ih => exact (restrict_sublist _ _).append (ih _)

theorem tube_mono {c d R a b S : ℝ} (rs : List History)
    (h : ∀ i : ℕ, i < rs.length → |(c+d*i)-(a+b*i)| + R ≤ S) :
    (tube c d R rs).Sublist (tube a b S rs) := by
  induction rs generalizing c a with
  | nil => exact .slnil
  | cons r rs ih =>
    have hs : band c R ⊆ band a S :=
      band_subset (by simpa using h 0 (by simp))
    apply List.Sublist.append
    · rw [← restrict_restrict hs r]
      apply restrict_sublist
    · apply ih
      intro i hi
      have hn := h (i+1) (by simpa)
      push_cast at hn
      convert hn using 3
      ring

def Leg (r : History) (x y : ℤ) (k : ℕ) : Prop :=
  ∃ w, Path r x w ∧ endpoint x w = y ∧ k ≤ score w

variable {r s : History} {x y z : ℤ} {k l : ℕ}

theorem leg_iff : Leg r x y k ↔ (fromSite x (y-x) k).hit r := by
  simp only [Leg,fromSite,endpoint_disp,eq_sub_iff_add_eq']

theorem Leg.mono (h : Leg r x y k) (hs : r.Sublist s) : Leg s x y k :=
  leg_iff.mpr ((fromSite _ _ _).mono hs (leg_iff.mp h))

theorem Leg.wait (r : History) (x : ℤ) : Leg r x x 0 :=
  (show Leg [] x x 0 from ⟨[],.nil _,rfl,le_rfl⟩).mono (List.nil_sublist _)

theorem Leg.append (h : Leg r x y k) (g : Leg s y z l) : Leg (r ++ s) x z (k+l) := by
  obtain ⟨u,p,rfl,hk⟩ := h
  obtain ⟨v,q,rfl,hl⟩ := g
  exact ⟨u++v,p.append q,endpoint_append _ _ _,by rw [score_append]; exact Nat.add_le_add hk hl⟩

theorem Leg.shift (h : Leg r x y k) (a : ℤ) :
    Leg (r.map (Equiv.addRight a)) (x+a) (y+a) k := by
  obtain ⟨w,p,rfl,hk⟩ := h
  exact ⟨w,p.shift a,endpoint_shift _ _ _,hk⟩

end
end KPZ
