module

public import KPZ.Matching.Gate

@[expose] public section

namespace KPZ.Matching

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Real Calibration Response Response.Coordinates Response.Coordinates.Band
open Response.Coordinates.Geometry

open ShortRows

variable {N : ℝ≥0} {T : Scale} {A B : World N} {P : Seed T A} {Q : Seed T B}
    {s : Row → ℝ} {y z : Input} {a b g l u v : ℝ} {x i j : ℤ} {m n : Bool}

variable {w : Window} {L : ℝ}

theorem World.slices (hy : A.At T.S z) (h : Covers T w) (P : Seed T A) :
    (frame N w.height (A.c,z)).slices = Coordinates.cuts N (A.c,z) := by
  have h₁ : read z A.first 0 =
      KPZ.join (read z A.first (-T.gate),read z (-T.gate) 0) :=
    funext (hy.mesh.append (horizons_start _ _ _) (horizons_subset _ _ _ T.neg_height)
      (horizons_subset _ _ _ T.zero) (by linarith only [P.room.left,T.real_pos,T.gate_le])
      (by linarith only [T.gate_pos']))
  have h₂ : read z 0 A.last =
      KPZ.join (read z 0 T.gate,read z T.gate A.last) :=
    funext (hy.mesh.append (horizons_subset _ _ _ T.zero) (horizons_subset _ _ _ T.height)
      (horizons_stop _ _ _) T.gate_pos'.le (by linarith only [P.room.right,T.real_pos,T.gate_le]))
  unfold first at h₁
  unfold last at h₂
  simp only [frame,h.height,CutFrame.slices,Coordinates.cuts,field_eq,h₁,h₂,Intervals.relabel_join]

namespace Change

variable (E : Change P Q s y z)
include E

theorem close_path (M : Middle T y) (m : Bool)
    (hL : 5*L ≤ T.τ*T.Z)
    (hu : ↑((A.J m).free (KPZ.join (Coordinates.cuts N (A.c,z)))-5*L) ≤
      A.arrival T m z M.x + ↑((score M.p:ℝ)+M.k+score M.q+A.departure T z M.stop)) :
    NearZero T.r T.w₀ M.x ∧ NearZero T.r T.w₀ M.stop ∧
      Boxed T.r T.D M.x M.p ∧ Boxed T.r T.D M.a M.q := by
  have hn := (WithBot.add_ne_bot.mp ((WithBot.bot_lt_coe _).trans_le hu).ne').1
  apply E.inside M (World.front_at E.new hn) (World.back_at E.new M.stop)
  rw [World.frontCost_eq hn,← WithBot.coe_add,WithBot.coe_le_coe] at hu
  have hc := E.comparison m
  unfold Geometry.value at hc
  unfold Middle.gain earned World.backCost World.last
  unfold World.first at hu
  linarith only [hc,hL,hu,mul_le_mul_of_nonneg_right T.τ_t T.Z_pos.le]

theorem confined (h : Covers T w) (m : Bool) (hL : 5*L ≤ T.τ*T.Z) :
    (A.J m).Confined (frame N w.height (A.c,z)) A.c.1 w.gate w.width L := by
  intro i p j q k hp hq hk hu
  obtain ⟨x,rfl⟩ : ∃ x, i = x+A.c.1 := ⟨i-A.c.1,by omega⟩
  obtain ⟨a,rfl⟩ : ∃ a, j = a+A.c.1 := ⟨j-A.c.1,by omega⟩
  have he : Allowed 0 (endpoint x p) a k := by
    simpa only [endpoint_shift,add_neg_cancel,add_neg_cancel_right]
      using hk.translate (-A.c.1)
  simp only [frame,h.height,field_segment,add_sub_cancel_right] at hp hq
  rw [E.center (by linarith only [T.gate_le,T.real_pos]) (by linarith only [T.real_pos])] at hp
  rw [E.center (by linarith only [T.real_pos]) (by linarith only [T.gate_le,T.real_pos])] at hq
  let M : Middle T y := ⟨x,a,p,q,k,hp,hq,he⟩
  rw [World.slices E.new h P,Prizes.optionPath,endpoint_shift] at hu
  simp only [frame,h.height] at hu
  obtain ⟨h₁,h₂,h₃,h₄⟩ := E.close_path M m hL hu
  rw [endpoint_shift]
  exact ⟨h.at_gate.mpr (by rw [add_sub_cancel_right]; exact h₁),
    h.at_gate.mpr (by rw [add_sub_cancel_right]; exact h₂),
    h.inside (by rw [add_sub_cancel_right]; exact h₃),
    h.inside (by rw [add_sub_cancel_right]; exact h₄)⟩

theorem within (h : Covers T w) (hL : 5*L ≤ T.τ*T.Z) : Within A.e N L w (A.c,z) :=
  ⟨P.fits_gate h,E.confined h false hL,E.confined h true hL⟩

end Change

end
end KPZ.Matching
