module

public import KPZ.Response.BandCuts
public import KPZ.Split

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

def earned (a b : ℝ) (w : List Move) := (score w:ℝ) - speed*(b-a)

def travel (w : List Move) := |(disp w:ℝ)|

def value (A M a b : ℝ) (w : List Move) := (earned a b w + A*travel w/M) / (4*A)

def Trigger (A M a b : ℝ) (w : List Move) := A ≤ earned a b w ∨ M ≤ travel w

variable {A M a b c : ℝ} {w u v : List Move}

theorem earned_append (a b c : ℝ) (u v : List Move) :
    earned a c (u++v) = earned a b u + earned b c v := by
  simp only [earned,score_append,Nat.cast_add]
  ring

theorem travel_nonneg (w : List Move) : 0 ≤ travel w := abs_nonneg _

theorem travel_append (u v : List Move) : travel (u++v) ≤ travel u + travel v := by
  rw [travel,disp_append,Int.cast_add]
  exact abs_add_le _ _

theorem value_append (hA : 0 < A) (hM : 0 < M) (a b c : ℝ) (u v : List Move) :
    value A M a c (u++v) ≤ value A M a b u + value A M b c v := by
  rw [value,value,value,earned_append a b c,← add_div,add_add_add_comm
    (earned a b u) _ (earned b c v),← add_div,← mul_add]
  exact div_le_div_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (travel_append u v) hA.le) hM.le) _) (by positivity)

theorem value_le (hA : 0 < A) (hM : 0 < M) (hs : travel w ≤ 2*M)
    (he : earned a b w ≤ 2*A) : value A M a b w ≤ 1 := by
  have hd : A*travel w/M ≤ 2*A := (div_le_iff₀ hM).mpr (by nlinarith)
  rw [value,div_le_iff₀ (by positivity : 0 < 4*A)]
  linarith

theorem value_neg (hA : 0 < A) (hM : 0 < M) (hs : travel w ≤ 2*M)
    (he : earned a b w ≤ -6*A) : value A M a b w ≤ -1 := by
  have hd : A*travel w/M ≤ 2*A := (div_le_iff₀ hM).mpr (by nlinarith)
  rw [value,div_le_iff₀ (by positivity : 0 < 4*A)]
  linarith

theorem Trigger.nonempty (h : Trigger A M a b w) (hA : 0 < A) (hM : 0 < M)
    (hab : a ≤ b) : 0 < w.length := by
  by_contra! he
  have hw := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)
  subst w
  rcases h with h|h
  · simp only [earned,score,Nat.cast_zero] at h
    linarith [mul_nonneg speed_pos.le (sub_nonneg.mpr hab)]
  · simp [travel] at h
    exact hM.not_ge h

private theorem single (hab : a ≤ b) (hw : w.length ≤ 1) :
    earned a b w ≤ 1 ∧ travel w ≤ 1 := by
  have he := (decision_bound 0 w).trans hw
  have hs : (score w:ℝ) ≤ (↑(1:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have ht : (disp w).natAbs ≤ 1 := by simpa [disp] using (Nat.le_of_add_right_le he)
  constructor
  · rw [Nat.cast_one] at hs
    exact (sub_le_self _ (mul_nonneg speed_pos.le (sub_nonneg.mpr hab))).trans hs
  · simpa [travel] using (show ((disp w).natAbs:ℝ) ≤ (↑(1:ℕ):ℝ) from Nat.cast_le.mpr ht)

variable {S : Set ℝ} {y : Input} {B : Box} {x : ℤ}

private theorem Mesh.first (h : Mesh S y) (hA : 1 ≤ A) (hM : 1 ≤ M)
    {f : ℕ → ℝ} (hf : Monotone f) (hs : ∀ j, f j ∈ S)
    (m : ℕ) (hh : ∀ j < m, (read y (f j) (f (j+1)) B).length ≤ 1)
    (hp : Path (read y (f 0) (f m) B) x w) :
    ¬Trigger A M (f 0) (f m) w ∨
    ∃ b ∈ S, f 0 ≤ b ∧ b ≤ f m ∧ ∃ u v, w = u++v ∧ Path (read y (f 0) b B) x u ∧
      Path (read y b (f m) B) (endpoint x u) v ∧ Trigger A M (f 0) b u ∧
      earned (f 0) b u ≤ 2*A ∧ travel u ≤ 2*M := by
  induction m generalizing w with
  | zero =>
    rw [h.empty (hs 0)] at hp
    cases hp
    left
    simp [Trigger,earned,travel,score,show 0 < A by linarith,show 0 < M by linarith]
  | succ m ih =>
    let h₀ := hf (Nat.zero_le m)
    let h₁ := hf m.le_succ
    have he := h.append (hs 0) (hs m) (hs _) h₀ h₁ B
    have hp' := hp
    rw [he] at hp'
    obtain ⟨u,v,rfl,hu,hv⟩ := hp'.split
    rcases ih (fun j hj => hh j (hj.trans m.lt_succ_self)) hu with hq|⟨b,hb,ha,ht,r,s,rfl,hr,hs',hd⟩
    · by_cases ht : Trigger A M (f 0) (f (m+1)) (u++v)
      · refine Or.inr ⟨_,hs _,h₀.trans h₁,le_rfl,_,[],(List.append_nil _).symm,hp,
          by rw [h.empty (hs _)]; exact .nil _,ht,?_⟩
        obtain ⟨he',hd⟩ := single h₁ (hv.length_le.trans (hh _ m.lt_succ_self))
        obtain ⟨hu',hv'⟩ := not_or.mp hq
        rw [earned_append (f 0) (f m)]
        exact ⟨by linarith,by linarith [travel_append u v]⟩
      exact Or.inl ht
    · rw [List.append_assoc]
      refine Or.inr ⟨b,hb,ha,ht.trans h₁,r,s++v,rfl,hr,?_,hd⟩
      rw [h.append hb (hs _) (hs _) ht h₁]
      rw [endpoint_append] at hv
      exact hs'.append hv

theorem Mesh.stop (h : Mesh S y) (hA : 1 ≤ A) (hM : 1 ≤ M)
    (ha : a ∈ S) (hc : c ∈ S) (hac : a ≤ c) (hp : Path (read y a c B) x w) :
    (earned a c w ≤ 2*A ∧ travel w ≤ 2*M) ∨
    ∃ b ∈ S, a ≤ b ∧ b ≤ c ∧ ∃ u v, w = u++v ∧ Path (read y a b B) x u ∧
      Path (read y b c B) (endpoint x u) v ∧ Trigger A M a b u ∧
      earned a b u ≤ 2*A ∧ travel u ≤ 2*M := by
  obtain ⟨f,m,hf,rfl,rfl,hs,hh⟩ := h.steps ha hc hac B
  refine (h.first hA hM hf hs m hh hp).imp_left ?_
  intro ht
  obtain ⟨hu,hv⟩ := not_or.mp ht
  exact ⟨by linarith,by linarith⟩

end Band

end Coordinates

end Response

end
end KPZ
