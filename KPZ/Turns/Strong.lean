module

public import KPZ.Turns.Panel

@[expose] public section

namespace KPZ.Turns

open MeasureTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

open Fields Fields.Contact Calibration Real PressureBlocks PressureBlocks.Dyad
open scoped Witness

variable {α δ η q M : ℝ} {T : ℕ}

namespace Flat

variable (F : Flat α)

theorem strong_panel {ζ θ u : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hθ : 0 < θ) (hu : 0 < u) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ i : ℕ in F.l, ∀ n : ℕ, δ*2^i ≤ (n:ℝ) → n ≤ T*duration i →
      ∃ (w d j : ℤ) (D : Box), 0 < w ∧ 0 < d ∧ (w:ℝ) ≤ ζ*Dyad.radius α i ∧
        n*angle α i+η*Dyad.radius α i ≤ (d:ℝ)*w ∧
        factor (-(2*u)) < meanFixed D n (θ/amplitude α i) (cell w j) (cell w (j+d)) := by
  obtain ⟨C,hC,hc⟩ := F.free_bound hT hθ
  obtain ⟨L,hL,hres⟩ := reserve hu
  obtain ⟨d,hd⟩ := exists_int_gt (((T:ℝ)+2)/ζ)
  have hd₀ : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) hd.le
  have hd' : 0 < d := by exact_mod_cast hd₀
  let P := (L+mass 1+C+1)/(δ/d)/θ
  have hm := mass_nonneg 1
  have hC' : 0 < C := by linarith
  have hP : 0 < P := by unfold P; positivity
  have he : θ*P*(δ/d) = L+mass 1+C+1 := by unfold P; field_simp
  let η := min 1 (u/(2*(θ*(2*P+T))))
  have hη : 0 < η := by unfold η; positivity
  have hη' : θ*(2*P*η+η*T) < u := by
    have hh : η*(2*(θ*(2*P+T))) ≤ u := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [hh,hu]
  let B := charge C L (θ*P) d
  refine ⟨η,hη,?_⟩
  have hw := panel_width F.toSetup T hδ hη (min_le_left _ _) hd' ((div_lt_iff₀ hζ).mp hd).le
  filter_upwards [F.eventually hc,F.eventually hw,F.edge_speed hP hη,
    F.weight_small hT hθ hη (-B),F.eventually ((amplitude_large F.alpha).eventually_ge_atTop
      (θ*speed))] with i hc hw hs hl hi n hn hn'
  obtain ⟨w,hw,hw₁,hw₂,hw₃,hw₄⟩ := hw n hn hn'
  have ha := amplitude_pos α i
  have hW := Dyad.radius_pos α i
  let z := θ/amplitude α i
  let p := P*amplitude α i/Dyad.radius α i
  have hz : 0 < z := div_pos hθ ha
  have hp : 0 < p := div_pos (mul_pos hP ha) hW
  have hz' : z*speed ≤ 1 := by
    unfold z
    rw [div_mul_eq_mul_div,div_le_iff₀ ha,one_mul]
    exact hi
  have hn₀ : 0 < n := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hn : (0:ℝ) < n)
  have hw' := hw₂.trans (mul_le_of_le_one_left hW.le hζ')
  obtain ⟨h₁,h₂⟩ := panel_rate α i hθ hP hw₁ hw'
  rw [he] at h₁
  have hb : charge C L (z*p*w) d ≤ B := by
    unfold B charge
    exact add_le_add_right (mul_le_mul_of_nonneg_right (add_le_add_left h₂ _) hd₀.le) _
  have hm : LocalBound n w z C := fun D x y =>
    hc n hn' D _ _ (Or.inl (short_cell hw' _))
  have h₃ : LineBound n (d*w) z B := by
    intro D x y hxy
    apply hl n hn' D
    have he : |y-x|=d*w := by
      have ht := mul_pos hd' hw
      rw [abs_eq_max_neg]
      omega
    rw [← Int.cast_sub,← Int.cast_abs,he,Int.cast_mul]
    exact hw₃
  suffices hh : ∃ j D, factor (-(2*u)) <
      meanFixed D n z (cell w j) (cell w (j+d)) by
    obtain ⟨j,D,hh⟩ := hh
    exact ⟨w,d,j,D,hw,hd',hw₂,hw₃,hh⟩
  by_contra! hn''
  have ht := tight_of_small hm hC'.le hw hz.le hz' hd' hL h₁ hb h₃ hres (fun D j => hn'' j D)
  exact (required_tilt hθ hP hη hn' hw₄ hη' hs).not_ge
    (ht.speed_bound hw hn₀ hz.le hp.le)

end Flat

end
end KPZ.Turns
