module

public import KPZ.Gain.Theorem
public import KPZ.Response.SingletonMeeting
public import KPZ.Response.CommonTerminal

@[expose] public section

namespace KPZ.Fields

open Response

theorem meeting {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1/2) : SingletonMeeting κ :=
  singleton_meeting angular_contraction beta_growth Centered.tail superlinear_loss
    beta_upper_growth hκ hκ'

theorem common_endpoints {ζ : ℝ} (hζ : 0 < ζ) : CommonEndpoints ζ := by
  have hκ : ζ/(2+2*ζ) < 1/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact (meeting (by positivity) hκ).common hζ angular_contraction Centered.tail
    beta_growth superlinear_loss

end KPZ.Fields
