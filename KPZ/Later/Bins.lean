module

public import KPZ.Later.Width

@[expose] public section

namespace KPZ.Later

open MeasureTheory Set Filter Penalty Road Local Junction
open scoped Classical
noncomputable section

variable {d c : Setup} {i j k t : ℤ} {ω : Inputs} {n m : ℕ}
open Access
variable {H : ℤ} {g T : ℕ}
variable {a b B Q R D : ℕ} {C L s : ℝ}

def columns (B D m : ℕ) (w : ℝ) :=
  (Finset.Icc (-((D*m:ℕ):ℤ)) (D*m:ℕ)).filter (fun x : ℤ => |(x:ℝ)| * B ≤ 6*w+B)

def sites (a B D m : ℕ) (w : ℝ) : Finset Point :=
  Finset.Ico (a:ℤ) ((a:ℤ)+m) ×ˢ columns B D m w

theorem card (a B : ℕ) (w : ℝ) (hm : 0 < m) (hL : 2*(D:ℝ)+1 ≤ L^2) :
    ((sites a B D m w).card:ℝ) ≤ (L*m)^2 := by
  have ha : (Finset.Ico (a:ℤ) ((a:ℤ)+m)).card = m := by rw [Int.card_Ico]; omega
  have hb : (columns B D m w).card ≤ 2*(D*m)+1 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Int.card_Icc]
    omega
  have hb' : ((columns B D m w).card:ℝ) ≤ 2*((D:ℝ)*m)+1 := by exact_mod_cast hb
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [sites,Finset.card_product,ha,Nat.cast_mul,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right hL (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg m)]

theorem mem_sites (h : Compatible c d C) (hB : 0 < B) (hQ : T ≤ Q*B)
    (hm : 0 < m) (hw : width c d ≤ C*m*T) (hD : 6*C*Q+1 ≤ D) (ω : Inputs)
    (hb : b ∈ Finset.Ico a (a+m)) :
    place c ((path d).site ω) T B b ∈ sites a B D m (width c d) := by
  let x := bin c ((path d).site ω) B (b*T)
  have hx : |(x:ℝ)| * B ≤ 6*width c d+B := bin_bound h.wide hB ω _
  have hQ' : (T:ℝ) ≤ (Q:ℝ)*B := by exact_mod_cast hQ
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 ≤ C * m := mul_nonneg h.nonneg (Nat.cast_nonneg _)
  have hl : |(x:ℝ)| ≤ (D:ℝ)*m := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hB : (0:ℝ) < B)
    linarith only [hx,hw,mul_le_mul_of_nonneg_left hQ' hn,
      mul_le_mul_of_nonneg_right hD (show (0:ℝ) ≤ m*B by positivity),
      mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg B)]
  have hl' : |x| ≤ ((D*m:ℕ):ℤ) := by exact_mod_cast hl
  rw [Finset.mem_Ico] at hb
  rw [sites,Finset.mem_product]
  refine ⟨Finset.mem_Ico.mpr ?_,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hl'),hx⟩⟩
  change (a:ℤ) ≤ b ∧ (b:ℤ) < a+m
  omega

theorem zone_bounds (c : Setup) (ht : T = b+16*B) {x : ℤ} {p : Point}
    (hp : p ∈ zone c T B b R (m,x)) :
    Panels.layer c (m*T) ≤ p.1 ∧ p.1 ≤ Panels.layer c ((m+1)*T) ∧
    x*B*c.f.drift-((R:ℤ)*b)*c.f.drift ≤ p.2 := by
  have h := And.intro hp.2.1 hp.2.2
  have hu := (abs_le.mp hp.1.2).1
  simp only [Setup.base,start,future,anchor,Prod.fst_sub,Prod.snd_sub,Prod.snd_zero,
    Nat.cast_mul,Nat.cast_ofNat,zero_mul,sub_zero] at hu h
  have hb : 0 ≤ (b:ℤ)*c.f.layers := by positivity
  have hb' : 0 ≤ (B:ℤ)*c.f.layers := by positivity
  simp only [Panels.layer,ht] at h ⊢
  push_cast at h ⊢
  refine ⟨?_,?_,by linarith only [hu]⟩ <;> linarith only [h.1,h.2,hb,hb']

theorem zone_space (hw : 1 ≤ width c d) (ht : T = b+16*B) (hu : (T:ℝ) ≤ s*width c d)
    (hH : 8+((R:ℝ)+1)*s ≤ H) {x : ℤ} (hx : |(x:ℝ)| * B ≤ 6*width c d+B) :
    (2-H)*d.f.drift ≤ x*B*c.f.drift-((R:ℤ)*b)*c.f.drift := by
  have hb : (b:ℝ) ≤ T := by exact_mod_cast (show b ≤ T by omega)
  have hB : (B:ℝ) ≤ T := by exact_mod_cast (show B ≤ T by omega)
  have hh := mul_le_mul_of_nonneg_right hH (zero_le_one.trans hw)
  have hn := mul_le_mul_of_nonneg_left (hb.trans hu) (Nat.cast_nonneg (α := ℝ) R)
  have h₁ := mul_le_mul_of_nonneg_right (neg_le_abs (x:ℝ)) (Nat.cast_nonneg (α := ℝ) B)
  have ha : (2-H)*width c d ≤ (x:ℝ)*B-R*b := by linarith only [hx,hh,hn,h₁,hB,hu]
  have he := mul_le_mul_of_nonneg_right ha (Int.cast_pos.mpr c.drift).le
  rw [mul_assoc,width_mul,sub_mul ((x:ℝ)*B)] at he
  exact_mod_cast he

theorem covers (hw : 1 ≤ width c d) (ht : T = b+16*B) (hu : (T:ℝ) ≤ s*width c d)
    (hH : 8+((R:ℝ)+1)*s ≤ H) (hl : cut d j + H*d.f.layers ≤ Panels.layer c (a*T))
    (hr : Panels.layer c ((a+m)*T) + H*d.f.layers ≤ cut d k)
    {z : Point} (hz : z ∈ sites a B D m (width c d)) :
    zone c T B b R z ⊆ interior d j k H := by
  rcases z with ⟨i,x⟩
  simp only [sites,columns,Finset.mem_product,Finset.mem_Ico,Finset.mem_filter] at hz
  obtain ⟨i,rfl⟩ : ∃ u : ℕ, i = (u:ℤ) := ⟨i.toNat,by omega⟩
  intro p hp
  have hp' := zone_bounds (m := i) c ht hp
  have hi := (Panels.layer_mono c).monotone (Nat.mul_le_mul_right T (by omega : a ≤ i))
  have hi' := (Panels.layer_mono c).monotone (Nat.mul_le_mul_right T (by omega : i+1 ≤ a+m))
  exact ⟨hl.trans (hi.trans hp'.1),le_trans (add_le_add_left (hp'.2.1.trans hi') _) hr,
    (zone_space hw ht hu hH hz.2.2).trans hp'.2.2⟩

end
end KPZ.Later
