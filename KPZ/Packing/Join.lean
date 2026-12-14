module

public import KPZ.Packing.Trials

@[expose] public section

namespace KPZ.Packing

open MeasureTheory Filter Topology Records
open scoped NNReal ENNReal Witness
noncomputable section

variable {b c u v r R s K : ℝ} {x y : ℤ} {n d m L j k w : ℕ}
  {rs us ts vs : List History}

theorem Direct.join (h : Direct c b L n rs)
    (hx : x ∈ band (c+r) u) (hy : y ∈ band (c+b*n+r) v)
    (hx' : |r| + u ≤ 50*L) (hy' : |r| + v ≤ 50*L)
    (ht : u+v ≤ (directSpeed b - |b|)*n) (hR : u+16*n ≤ R) :
    Cross (c+r) b R rs x y 0 := by
  have h₁ : x ∈ band c (50*L) := band_subset (by simpa using hx') hx
  have h₂ : y ∈ band (c+b*n) (50*L) := band_subset (by simpa using hy') hy
  have hb : |b*n| = |b| * (n:ℝ) := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hd : |(y:ℝ)-x| ≤ directSpeed b*n := by
    rw [mem_band,abs_le] at hx hy
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hb.le).1,(abs_le.mp hb.le).2]
  apply (h x h₁ y h₂ hd).widen
  intro i _
  rw [add_sub_add_right_eq_sub]
  exact (add_le_add (mem_band.mp hx) le_rfl).trans hR

theorem short_connector (hb : |b| < 1) (hs : 1 ≤ s) (hL : s ≤ L)
    (hR : 1+16*n ≤ R) (ht : 2 ≤ (directSpeed b - |b|)*n) (h : Direct c b L n rs) :
    Connector c b s R n rs := by
  intro r hr x hx y hy
  have hy' := (profile_upper hb.le).trans speed_le_nine
  refine ⟨0,h.join hx hy (by linarith) (by linarith) (by linarith) hR,?_⟩
  rw [Nat.cast_zero]
  linarith [mul_le_mul_of_nonneg_right hy' (Nat.cast_nonneg n),Nat.cast_nonneg (α := ℝ) n]

theorem long_connector (hb : |b| < 1) (hK : 0 ≤ K)
    (hw : 1 ≤ w) (hj : 1 ≤ j) (hs : 2^j*w = 2^k) (hL : 2^k ≤ L) (ha : j^2*w ≤ L)
    (ht : 41*(↑(j^2*w:ℕ):ℝ) ≤ (directSpeed b - |b|)*d)
    (hR : 40*(↑(j^2*w:ℕ):ℝ) + 32*d + K*w ≤ R)
    (hu : us.length = d) (hv : ts.length = m)
    (h₁ : Direct c b L d us) (h₂ : Tried (c+b*d) b K j w ts)
    (h₃ : Direct (c+b*((d+m:ℕ):ℝ)) b L d vs) :
    Connector c b (2^k) R (d+m+d) (us++ts++vs) := by
  intro r hr x hx y hy
  let a := (↑(j^2*w:ℕ):ℝ)
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast hw
  have ha' : (w:ℝ) ≤ a :=
    Nat.cast_le.mpr (Nat.le_mul_of_pos_left w (Nat.one_le_pow 2 j hj))
  have hu' : a ≤ L := Nat.cast_le.mpr ha
  have hl : (2:ℝ)^k ≤ L := by exact_mod_cast hL
  have hk := mul_nonneg hK (Nat.cast_nonneg w)
  have hd := Nat.cast_nonneg (α := ℝ) d
  obtain ⟨z,hz,t,f,l,hc,he⟩ := h₂.near hw hj hs hr
  have ht₁ : t ∈ band (c+b*d+r) (40*a) :=
    band_subset (by linarith) hc.1
  have hf₁ : f ∈ band (c+b*((d+m:ℕ):ℝ)+r) (40*a) := by
    apply band_subset _ hc.2.1
    rw [hv,Nat.cast_add,show z+b*m-(c+b*((d:ℝ)+m)+r) = z-(c+b*d+r) by ring]
    linarith
  have hp := h₁.join (R := R) hx ht₁ (by linarith) (by linarith) (by linarith) (by linarith)
  have hm : Cross (c+b*d+r) b R ts t f l := by
    apply hc.widen
    intro i _
    rw [add_sub_add_right_eq_sub]
    linarith
  rw [show c+b*((d+m+d:ℕ):ℝ)+r = c+b*((d+m:ℕ):ℝ)+b*d+r by
    rw [Nat.cast_add,mul_add,← add_assoc]] at hy
  have hq := h₃.join (R := R) hf₁ hy (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show c+b*d+r = c+r+b*us.length by rw [hu]; ring] at hm
  rw [show c+b*((d+m:ℕ):ℝ)+r = c+r+b*(us++ts).length by rw [List.length_append,hu,hv]; ring] at hq
  refine ⟨l,by simpa using (hp.append hm).append hq,?_⟩
  rw [Nat.cast_add,Nat.cast_add]
  rw [hv] at he
  linarith [mul_le_mul_of_nonneg_right ((profile_upper hb.le).trans speed_le_nine) hd]

end
end KPZ.Packing
