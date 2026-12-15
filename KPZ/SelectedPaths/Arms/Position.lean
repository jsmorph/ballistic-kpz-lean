module

public import KPZ.SelectedPaths.Arms.Bias

@[expose] public section

namespace KPZ.SelectedPaths.Arms

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
open Penalty Road Local Junction Tests Hull Lower Sharp

noncomputable section

variable {Λ J P T m n R D : ℕ} {c : Setup} {ω η : Inputs} {g : Grid}
  {i j k t : ℤ} {u v w : Vertex} {q A B h ζ δ ε : ℝ}

def place (g : Grid) (c : Setup) (i k : ℤ) : Point :=
  (i*c.f.layers+(k-12800*i)*((c.f.layers:ℤ)/g.rows),
    i*c.f.drift-(k-12800*i)*(c.f.drift/g.rows))

@[simp] theorem place_zero (g : Grid) (c : Setup) : place g c 0 0 = 0 :=
  Prod.ext (by simp [place]) (by simp [place])

theorem place_add (g : Grid) (c : Setup) (i j k t : ℤ) :
    place g c (i+j) (k+t) = place g c i k + place g c j t := by
  ext <;> simp [place] <;> ring

theorem place_neg (g : Grid) (c : Setup) (i k : ℤ) :
    place g c (-i) (-k) = -place g c i k := by
  ext <;> simp [place] <;> ring

theorem place_period (hg : FrameAt g c) (i j : ℤ) :
    place g c i (row g i j) = c.base (tile i j) := by
  have ht : (g.rows:ℤ) ∣ c.f.layers := by exact_mod_cast hg.time_int
  ext <;> simp only [place,row,add_sub_cancel_left,mul_assoc (g.rows:ℤ) j,
    mul_left_comm (g.rows:ℤ) j,
    Int.mul_ediv_cancel' ht,Int.mul_ediv_cancel' hg.space_int,Setup.base,tile] <;> ring

theorem place_turns (hg : FrameAt g c) (i k : ℤ) :
    place g c i (k-(phase g i k).val) = c.base (tile i (turns g i k)) := by
  rw [← place_period hg,show k-(phase g i k).val = row g i (turns g i k) by
    linarith only [unravel g i k]]

theorem place_coords (hg : FrameAt g c) (i k : ℤ) :
    time c (origin (place g c i k)) = levelTime g i k ∧
    space c (origin (place g c i k)) = (1+g.s)*i-k*g.σ := by
  have he {v : ℤ} (hv : (g.rows:ℤ) ∣ v) :
      ((v/g.rows:ℤ):ℝ) = (v:ℝ)*g.σ := by
    have h : (g.rows:ℝ)*((v/g.rows:ℤ):ℝ) = v := by exact_mod_cast Int.mul_ediv_cancel' hv
    apply mul_left_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr g.rows_pos).ne'
    rw [h,mul_left_comm, mul_comm (g.rows:ℝ),g.σ_mul,mul_one]
  have ht := he (show (g.rows:ℤ) ∣ c.f.layers by exact_mod_cast hg.time_int)
  rw [Int.cast_natCast] at ht
  rw [origin,time_site,space_site,levelTime]
  simp only [place,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,ht,
    he hg.space_int,g.s_eq]
  have := c.drift
  have := c.layers
  constructor <;> field_simp <;> ring

theorem along_place (hg : FrameAt g c) (i k : ℤ) :
    along c (origin (place g c i k)) = i := by
  rw [along,(place_coords hg i k).1,(place_coords hg i k).2,levelTime]; ring

theorem time_place (hg : FrameAt g c) (i k : ℤ) (v : Vertex) :
    time c (v.shift (place g c i k)) = time c v + levelTime g i k := by
  rw [time_shift,← (place_coords hg i k).1,origin,time_site]

theorem ordinate_place (hg : FrameAt g c) (i k : ℤ) (v : Vertex) :
    ordinate g c (v.shift (place g c i k)) = ordinate g c v + k*g.σ := by
  have hx := (place_coords hg i k).2
  rw [origin,space_site] at hx
  simp only [ordinate,across,along,time_place hg,space_shift,hx,levelTime]
  ring

theorem band_place (hg : FrameAt g c) (i k j : ℤ) (v : Vertex) :
    Sharp.band g c (j+k) (v.shift (place g c i k)) ↔ Sharp.band g c j v := by
  rw [Sharp.band,Sharp.band,ordinate_place hg,Int.cast_add,add_mul]
  ring_nf

theorem place_near (hg : FrameAt g c) (i k : ℤ) {x : Point} (hx : x ∈ Local.box c.f 0 200) :
    x + place g c i k ∈ neighborhood g c i k := by
  obtain ⟨hu,hv⟩ := origin_small g hx
  rw [neighborhood,Set.mem_ofPred_eq,origin_add,time_place hg,ordinate_place hg,
    add_sub_cancel_right,add_sub_cancel_right]
  exact ⟨hu.trans (by norm_num),hv.trans (by norm_num)⟩

theorem place_small (hg : FrameAt g c) (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 1) (p : Fin g.rows) :
    place g c i (0-p.val) ∈ Local.box c.f 0 4 := by
  have ht := place_coords hg i (0-p.val)
  have h₁ : 0 ≤ (i:ℝ) := by exact_mod_cast hi
  have h₂ : (i:ℝ) ≤ 1 := by exact_mod_cast hi'
  have hv := phase_bounds p
  have hb : |time c (origin (place g c i (0-p.val)))| ≤ 4 ∧
      |space c (origin (place g c i (0-p.val)))| ≤ 4 := by
    rw [ht.1,ht.2,abs_le,abs_le]
    simp only [levelTime,zero_sub,Int.cast_neg,Int.cast_natCast]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
      linarith only [h₁,h₂,hv,mul_nonneg g.s_pos.le h₁,
        mul_le_of_le_one_right g.s_pos.le h₂,g.s_le]
  rw [origin,time_site,space_site,abs_div,abs_div,abs_of_pos c.scale.drift_real,
    abs_of_nonneg (Nat.cast_nonneg c.f.layers : 0 ≤ (c.f.layers:ℝ)),
    div_le_iff₀ (Nat.cast_pos.mpr c.layers),div_le_iff₀ c.scale.drift_real] at hb
  simp only [Local.box,Set.mem_ofPred_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,Nat.cast_ofNat]
  exact_mod_cast hb

end
end KPZ.SelectedPaths.Arms
