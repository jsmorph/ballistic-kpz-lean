module

public import KPZ.Response.BandStop
public import KPZ.Response.BandChain

@[expose] public section

namespace KPZ

open MeasureTheory Filter Topology Real
open scoped NNReal
noncomputable section

namespace Response

open Intervals ProbabilityTheory

namespace Coordinates

namespace Band

def row (u s : ℝ) (i : ℕ) := u + i*s

def bin (L : ℝ) (x : ℤ) := ⌊(x:ℝ)/L⌋

def events (S : Set ℝ) (u s A L : ℝ) (R : ℕ) : Events := fun i j =>
  {y | ∃ a ∈ S, ∃ b ∈ S, row u s i ≤ a ∧ a < b ∧ b ≤ row u s (i+1) ∧
    ∃ (x : ℤ) (B : Box) (w : List Move), bin L x = j ∧ Path (read y a b B) x w ∧
      Trigger A (R*L) a b w ∧ -6*A < earned a b w}

variable {S : Set ℝ} {u s A L a b : ℝ} {x z : ℤ} {R i : ℕ} {w v : List Move}

theorem row_mono (u : ℝ) (hs : 0 ≤ s) : Monotone (row u s) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hs) _

theorem bin_bounds (hL : 0 < L) (x : ℤ) :
    bin L x * L ≤ (x:ℝ) ∧ (x:ℝ) < bin L x * L + L := by
  have h := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((x:ℝ)/L))
  rw [add_mul,one_mul] at h
  exact ⟨(le_div_iff₀ hL).mp (Int.floor_le _),h⟩

theorem bin_near (hL : 0 < L) (x : ℤ) :
    |(x:ℝ) - bin L x * L| ≤ L := by
  obtain ⟨h₁,h₂⟩ := bin_bounds hL x
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mem_window_of_real {j k : ℤ} {n : ℕ} (h : |(k:ℝ)-j| ≤ n) : k ∈ window j n := by
  rw [mem_window]
  have hh : ((k-j).natAbs:ℝ) ≤ n := by simpa using h
  exact Nat.cast_le.mp hh

theorem bin_gap (hL : 0 < L) {x z : ℤ} {n : ℕ}
    (h : |(z:ℝ)-x| ≤ n*L) : bin L z ∈ window (bin L x) (n+2) := by
  apply mem_window_of_real
  apply le_of_mul_le_mul_right _ hL
  rw [← abs_of_pos hL,← abs_mul,sub_mul,abs_of_pos hL,Nat.cast_add,Nat.cast_ofNat]
  have h₁ := abs_le.mp (bin_near hL x)
  have h₂ := abs_le.mp (bin_near hL z)
  have h₃ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem displacement (x : ℤ) (w : List Move) :
    |(endpoint x w:ℝ)-x| = travel w := by simp [endpoint_disp,travel]

theorem bin_step (hL : 0 < L) (x : ℤ) (h : travel w ≤ 2*(R*L)) :
    bin L (endpoint x w) - bin L x ∈ window 0 (2*R+2) := by
  have hg : |(endpoint x w:ℝ)-x| ≤ ((2*R:ℕ):ℝ)*L := by
    rw [displacement,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact h
  simpa only [mem_window,sub_zero] using bin_gap hL hg

private theorem trigger_mono (h : Trigger A L a b w) (he : endpoint x v = endpoint x w)
    (hs : score w ≤ score v) : Trigger A L a b v := by
  rw [endpoint_disp,endpoint_disp] at he
  refine h.imp (fun hh => hh.trans (sub_le_sub (Nat.cast_le.mpr hs) le_rfl)) ?_
  unfold travel
  rw [add_left_cancel he]
  exact id

theorem events_increasing (S : Set ℝ) (u s A L : ℝ) (R i : ℕ) (j : ℤ) :
    Rings.Increasing (events S u s A L R i j) := by
  rintro _ _ hy hz h ⟨a,ha,b,hb,hs,ht,h₁,x,B,w,hx,hw,he,h₂⟩
  obtain ⟨v,hv,hv',h₃,_⟩ := hw.insert (hy.read_sublist hz h a b B)
  exact ⟨a,ha,b,hb,hs,ht,h₁,x,B,v,hx,hv,trigger_mono he hv' h₃,
    h₂.trans_le (sub_le_sub (Nat.cast_le.mpr h₃) le_rfl)⟩

variable {y : Input} {B : Box}

theorem Mesh.divide (h : Mesh S y) (hA : 1 ≤ A) {M c : ℝ} (hM : 1 ≤ M)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≤ b) (hac : a ≤ c)
    (hp : Path (read y a b B) x w) :
    value A M a b w ≤ 1 ∨
    ∃ d ∈ S, a ≤ d ∧ d ≤ c ∧ d ≤ b ∧ ∃ r q, w = r++q ∧ Path (read y a d B) x r ∧
      Path (read y d b B) (endpoint x r) q ∧ value A M a d r ≤ 1 ∧ travel r ≤ 2*M ∧
      ((d = c ∧ c < b) ∨ (a < d ∧ 0 < r.length ∧ Trigger A M a d r)) := by
  have h₁ : min c b ∈ S := (min_choice c b).elim (fun he => he.symm ▸ hc) (fun he => he.symm ▸ hb)
  have h₂ := le_min hac hab
  have h₃ := min_le_right c b
  rw [h.append ha h₁ hb h₂ h₃] at hp
  obtain ⟨u,v,rfl,hu,hv⟩ := hp.split
  have h₄ := zero_lt_one.trans_le hA
  have h₅ := zero_lt_one.trans_le hM
  rcases h.stop hA hM ha h₁ h₂ hu with ⟨he,ht⟩|⟨d,hd,hda,hdb,r,q,rfl,hr,hq,he,hs,ht⟩
  · have hu' := value_le h₄ h₅ ht he
    rcases lt_or_ge c b with hcb|hbc
    · exact Or.inr ⟨_,h₁,h₂,min_le_left _ _,h₃,_,_,rfl,hu,hv,hu',ht,
        Or.inl ⟨min_eq_left hcb.le,hcb⟩⟩
    rw [min_eq_right hbc,h.empty hb] at hv
    rw [min_eq_right hbc] at hu'
    have hnil : v = [] := by cases hv; rfl
    rw [hnil,List.append_nil]
    exact Or.inl hu'
  · have hn := he.nonempty h₄ h₅ hda
    have hlt : a < d := hda.lt_of_ne fun had => by
      rw [← had,h.empty ha] at hr
      cases hr
      exact (lt_irrefl _ hn)
    rw [List.append_assoc]
    refine Or.inr ⟨d,hd,hda,hdb.trans (min_le_left _ _),hdb.trans h₃,r,q++v,rfl,hr,?_,
      value_le h₄ h₅ ht hs,ht,Or.inr ⟨hlt,hn,he⟩⟩
    rw [h.append hd h₁ hb hdb h₃]
    rw [endpoint_append] at hv
    exact hq.append hv

end Band

end Coordinates

end Response

end
end KPZ
