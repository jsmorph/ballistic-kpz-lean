module

public import KPZ.Witness.Cut

@[expose] public section

namespace KPZ.Witness

open MeasureTheory Filter
open scoped ENNReal
noncomputable section

namespace Grid

variable (G : Grid)

def Trigger (K r : ℝ) (z : Label) (a : ℕ) (w : List Mark) : Prop :=
  min (total (G.fee (slopePlus G.b)) w) (total (G.fee (slopeMinus G.b)) w) < -r ∨
  a = G.tick z + G.span ∧ w.length = G.span ∧ profile G.b * G.L - K*G.s < gain w

def test (K r : ℝ) (z : Label) : Test History := fun a rs =>
  ∃ (u v : List History) (w : List Mark) (x : ℤ),
    rs = u ++ w.map Mark.raw ++ v ∧ Run x w ∧
    G.Within z (a+u.length) x w ∧ G.Trigger K r z (a+u.length) w

theorem extensible (K r : ℝ) (z : Label) : Extensible (G.test K r z) := by
  rintro a l rs t ⟨u,v,w,x,rfl,hw,hb,he⟩
  exact ⟨l++u,v++t,w,x,by simp [List.append_assoc],hw,
    by simpa [add_assoc] using hb,by simpa [add_assoc] using he⟩

variable {G} {K r : ℝ} {a : ℕ} {x : ℤ} {z : Label} {u w v : List Mark}

theorem Within.test (h : G.Within z a x w) (hw : Run x w) (he : G.Trigger K r z a w) :
    G.test K r z a (w.map Mark.raw) :=
  ⟨[],[],w,x,by simp,hw,h,he⟩

theorem Within.subtest (h : G.Within z a x (u++w++v)) (hw : Run x (u++w++v))
    (he : G.Trigger K r z (a+u.length) w) : G.test K r z a ((u++w++v).map Mark.raw) := by
  refine ⟨u.map Mark.raw,v.map Mark.raw,w,x+net u,by simp,hw.middle,?_,?_⟩
  · simpa using h.middle
  · simpa using he

theorem trigger_of_deficit (h : total (G.fee (middle G.b)) w < -r) :
    G.Trigger K r z a w := by
  left
  rw [defect_split]
  exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg G.gap_nonneg (abs_nonneg _))) h

theorem Within.detects (h : G.Within z a x w) (hw : Run x w) :
    Detects Mark.raw (G.fee (Witness.middle G.b)) r (G.test K r z) a w := by
  rintro u v t rfl he
  exact h.middle.test hw.middle (trigger_of_deficit he)

theorem duration_split (n : ℕ) (h : n + G.span ≤ w.length) :
    ∃ u v t, w = u++t++v ∧ u.length = n ∧ t.length = G.span := by
  refine ⟨w.take n,(w.drop n).drop G.span,(w.drop n).take G.span,?_,?_,?_⟩
  · rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  · rw [List.length_take]
    omega
  · rw [List.length_take,List.length_drop]
    omega

theorem middle_test (h : G.Fine K r) (hs : G.Short (u++w++v))
    (hl : w.length = G.span) (ht : a = G.tick z + G.span)
    (hd : total (G.fee (middle G.b)) w < 3*r) : G.Trigger K r z a w := by
  refine Or.inr ⟨ht,hl,?_⟩
  have hm : |middle G.b * G.shift w| ≤ |middle G.b| * (4*G.s) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hs.middle (abs_nonneg _)
  rw [defect,hl,span,time_mul] at hd
  linarith [(abs_le.mp hm).1,h.score]

theorem duration_test (h : G.Fine K r) (a : ℕ) (hw : Run x w) (hs : G.Short w)
    (hl : w.length = 2*G.span) (hd : total (G.fee (middle G.b)) w < r) :
    G.test K r (G.idx a x) a (w.map Mark.raw) := by
  obtain ⟨ha,hb⟩ := G.tick_idx a x
  obtain ⟨u,v,t,rfl,hu,ht⟩ := duration_split (G.tick (G.idx a x)+G.span-a)
    (w := w) (G := G) (by omega)
  have hf := hs.within a x
  rw [total_append,total_append] at hd
  by_cases hp : total (G.fee (middle G.b)) u < -r
  · have h₁ : G.Within (G.idx a x) a x ([]++u++(t++v)) := by
      simpa [List.append_assoc] using hf
    simpa [List.append_assoc] using h₁.subtest
      (by simpa [List.append_assoc] using hw) (trigger_of_deficit (K := K) hp)
  by_cases hq : total (G.fee (middle G.b)) v < -r
  · have h₁ : G.Within (G.idx a x) a x ((u++t)++v++[]) := by simpa using hf
    simpa using h₁.subtest (by simpa using hw) (trigger_of_deficit (K := K) hq)
  exact hf.subtest hw (middle_test h hs ht (by omega) (by linarith))

theorem full_test (h : G.Fine K r) (a : ℕ) (hw : Run x w) (hs : G.Short w)
    (hf : G.Full w) (hd : total (G.fee (middle G.b)) w < r) :
    G.test K r (G.idx a x) a (w.map Mark.raw) := by
  rcases hf with ht|ht
  · exact duration_test h a hw hs ht hd
  · apply (hs.within a x).test hw
    left
    rw [defect_split]
    linarith [h.exit,mul_le_mul_of_nonneg_left ht G.gap_nonneg]

theorem peel (h : G.Fine K r) (a : ℕ) (hw : Run x w) :
    ∃ N, w.length ≤ (N+1)*(2*G.span) ∧
      Pieces Mark.raw (G.fee (middle G.b)) r (G.test K r) N (G.idx a x) a w := by
  induction hn : w.length using Nat.strong_induction_on generalizing a x w with
  | ind n ih =>
    rcases G.cut w with hs|⟨u,v,rfl,hu,hs,hf⟩
    · exact ⟨0,by simpa [hn] using hs.1,.last ((hs.within a x).detects hw)⟩
    · rw [List.length_append] at hn
      obtain ⟨h₁,h₂⟩ := hw.split
      obtain ⟨N,hl,hp⟩ := ih v.length (by omega) (a+u.length) h₂ rfl
      refine ⟨N+1,?_,.cut ((hs.within a x).detects h₁) (full_test h a h₁ hs hf)
        (G.near a x u hs.1 hs.bound) hp⟩
      rw [add_mul (N+1) 1,one_mul]
      have := hs.1
      omega

theorem crowded {n D : ℕ} {rs : List History} {y : ℤ} {k : ℕ} (h : G.Fine K r)
    (hD : 4 ≤ D) (hn : D*(2*G.L) < n) (hl : rs.length = n*G.d)
    (hs : ∀ t ∈ rs, t.length ≤ 1) (hp : Leg rs.flatten 0 y k)
    (he : profile G.b * n + middle G.b * (y - G.b*n) - k < r/(8*G.L)*n) :
    ∃ N ≥ D, Many (G.test K r) (0,0) N (N/16) 0 rs := by
  obtain ⟨w,hw,rfl,rfl,hk⟩ := mark_leg hp hs
  rw [List.length_map] at hl
  obtain ⟨N,ht,hp⟩ := peel h 0 hw
  have ht' : n ≤ (N+1)*(2*G.L) := by
    apply Nat.le_of_mul_le_mul_right _ G.hd
    simpa [hl,span,mul_assoc] using ht
  have hd : D ≤ N := by
    by_contra! hc
    exact hn.not_ge (ht'.trans (Nat.mul_le_mul_right _ hc))
  have hb : (n : ℝ) ≤ N * (4*G.L : ℝ) := by
    have hu : n ≤ N*(4*G.L) := by
      rw [← mul_assoc]
      rw [← mul_assoc] at ht'
      exact ht'.trans (Nat.mul_le_mul_right _ (by omega))
    exact_mod_cast hu
  have hr : r/(8*G.L)*n ≤ N*r/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by have := G.hL; positivity)]
    linarith [mul_le_mul_of_nonneg_left hb h.pos.le]
  have hi : G.idx 0 0 = (0,0) := by simp [idx,rel]
  rw [hi] at hp
  refine ⟨N,hd,hp.many h.pos (fun p _ => G.fee_bound h p) (G.extensible K r) (hD.trans hd) ?_⟩
  rw [defect,shift,hl,time_mul]
  rw [zero_add] at he
  linarith [(Nat.cast_le (α := ℝ)).mpr hk]

end Grid

end
end KPZ.Witness
