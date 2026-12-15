module

public import KPZ.ReferenceSpatial.Mirror
public import KPZ.ReferenceSpatial.Planar

@[expose] public section

namespace KPZ.ReferenceSpatial

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference Set

variable {i j k l : ℤ} {n m r s t : ℕ} {a b c d p q u v x y h A B C D K M R : ℝ}
  {z z' : Environment}
variable {f g : Track}

theorem mirror_close (hf : Route f (-m) 0 (2*m)) (ht : t ≤ 2*m) :
    mirror m f (2*m-t) = -(m:ℤ)-f t ∨ mirror m f (2*m-t) = -(m:ℤ)-f t-1 := by
  unfold mirror
  rcases ht.eq_or_lt with he|hl
  · rw [show 2*m-(2*m-t-1) = t by omega]
    exact Or.inl rfl
  rw [show 2*m-(2*m-t-1) = t+1 by omega]
  have := hf.step t hl
  omega

theorem offset_far (hf : Route f (-m) 0 (2*m)) (ht : t ≤ 2*m)
    (h : 4+2*B ≤ |2*((f t:ℝ)-↑(-(m:ℤ)))-(t:ℝ)|) :
    B ≤ |(offset (2*m-t) (f t):ℝ)| ∧
      B ≤ |(offset (2*m-(2*m-t)) (mirror m f (2*m-t)):ℝ)| := by
  have hlo : |2*(offset (2*m-t) (f t):ℝ)+(2*((f t:ℝ)-↑(-(m:ℤ)))-(t:ℝ))| ≤ 1 := by
    exact_mod_cast (show |2*offset (2*m-t) (f t)+(2*(f t- -(m:ℤ))-(t:ℤ))| ≤ 1 by
      unfold offset
      rw [abs_le]
      omega)
  have hhi : |2*(offset (2*m-(2*m-t)) (mirror m f (2*m-t)):ℝ)-
      (2*((f t:ℝ)-↑(-(m:ℤ)))-(t:ℝ))| ≤ 3 := by
    have hu := mirror_close hf ht
    exact_mod_cast (show |2*offset (2*m-(2*m-t)) (mirror m f (2*m-t))-
        (2*(f t- -(m:ℤ))-(t:ℤ))| ≤ 3 by
      unfold offset
      rw [abs_le]
      omega)
  rw [abs_le] at hlo hhi
  constructor <;> by_contra! hz <;> rw [abs_lt] at hz <;>
    rcases le_abs.mp h with h|h <;> linarith only [h,hlo,hhi,hz]

theorem confined_of_low (hs : -2*A ≤ Reference.point z (-m) (2*m) 0)
    (h : z ∉ High m A B) (h' : turn m z ∉ High m A B) :
    Confined (-m) m (4+2*B) z := by
  obtain ⟨f,hf⟩ := optimal (m := 2*m) z (show -(m:ℤ) ≤ 0 by omega) (by omega)
  refine ⟨f,by rwa [add_neg_cancel],?_⟩
  intro t ht
  by_contra! he
  obtain ⟨hp,hq⟩ := offset_far hf.toRoute ht he.le
  have hu := hf.toRoute.prefix ht
  have hv := mirror_route hf.toRoute (t := 2*m-t) (by omega)
  rw [← hf.score,price_reflect z f ht] at hs
  apply h
  refine high_of_point ht hu.ends.1 hu.ends.2 hp ?_
  have hn : Reference.point (turn m z) (-m) (2*m-t) (mirror m f (2*m-t)) < -A :=
    lt_of_not_ge fun hl => h' (high_of_point (by omega) hv.ends.1 hv.ends.2 hq hl)
  linarith only [hs,hu.bound z,(hv.bound (turn m z)).trans_lt hn]

end
end KPZ.ReferenceSpatial
