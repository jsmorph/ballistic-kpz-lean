module

public import KPZ.Recovery.Sites
public import KPZ.Sharp.Output.Read

@[expose] public section

namespace KPZ.Recovery

open MeasureTheory Set Filter Penalty Road Local Junction Tests Realize
open scoped Classical
noncomputable section

open Sharp.Output

namespace Link

variable {c : Setup} (l : Link c) {ω η : Inputs} {i k t x y : ℤ}

def data (ω : Inputs) := (c.node l.P 0 ω,c.node l.P (finish l.T l.j) ω,l.path ω)

theorem data_measurable : Measurable l.data :=
  (c.node_measurable _ _).prodMk ((c.node_measurable _ _).prodMk
    ((measurable_of_countable paths).comp (cheapest_measurable _ _ _ _ _)))

theorem data_uses : Uses (domain c l.P l.T l.j l.S) l.data := by
  intro ω η h
  exact Prod.ext (c.node_uses _ _ _ _ fun p hp => h p (domain_initial hp))
    (Prod.ext (c.node_uses _ _ _ _ fun p hp => h p (domain_final hp))
      (congrArg paths (cheapest_uses _ _ _ _ _ ω η h)))

theorem read_iff (ω : Inputs) (i t x : ℤ) :
    (l.Covers ω t i ∧ Vertex.site t x ∈ l.trace ω i) ↔
      Route.includes (l.origin i) t x (l.data (shift (l.origin i) ω)) := by
  rw [Covers,l.start_next,l.start_here ω i,trace_eq,and_assoc]
  rfl

theorem present_measurable (t x : ℤ) : Measurable (fun ω => l.Present ω t x) := by
  simp_rw [Present,read_iff]
  exact Measurable.exists fun i =>
    ((measurable_of_countable (Route.includes (l.origin i) t x)).comp l.data_measurable).comp
      (shift_law c.Λ _).measurable

theorem site_measurable (t : ℤ) : Measurable (fun ω => l.site ω t) := by
  intro S _
  have he : (fun ω => l.site ω t) ⁻¹' S = {ω | ∃ x ∈ S, l.Present ω t x} := by
    ext ω
    exact ⟨fun h => ⟨_,h,l.site_present ω t⟩,fun ⟨x,hx,h⟩ => by
      change l.site ω t ∈ S
      rwa [l.site_eq h]⟩
  rw [he]
  exact measurableSet_setOfPred.mpr (Measurable.exists fun x =>
    measurable_const.and (l.present_measurable t x))

theorem read (h : l.Covers ω t i) (hx : Vertex.site t x ∈ l.trace ω i)
    (he : ∀ p ∈ domain c l.P l.T l.j l.S, Agree ω η (p+l.origin i)) :
    l.site η t = x := by
  have hd := l.data_uses (shift (l.origin i) ω) (shift (l.origin i) η)
    (fun p hp => (agree_shift _ _ _ _).mpr (he _ hp))
  refine l.site_eq ⟨i,(l.read_iff _ _ _ _).mpr ?_⟩
  rw [← hd]
  exact (l.read_iff _ _ _ _).mp ⟨h,hx⟩

theorem follows (hx : Vertex.site t x ∈ l.trace ω i) : l.site ω t = x := by
  obtain ⟨_,hw⟩ := l.segment_walk ω i
  obtain ⟨_,_,_,_,_,_,hl,hu⟩ := hw.split hx
  rcases hu.time.eq_or_lt with he|he
  · have hy := height_unique hw hx hw.last he
    refine l.site_eq ⟨i+1,⟨he.ge,he.trans_lt (l.height ω (lt_add_one _))⟩,?_⟩
    rw [hy]
    exact List.mem_cons_self
  exact l.site_eq ⟨i,⟨hl.time,he⟩,hx⟩

theorem matched (ω : Inputs) (i : ℤ) : ∀ v ∈ l.trace ω i, Matches (l.site ω) v := by
  obtain ⟨_,hw⟩ := l.segment_walk ω i
  obtain ⟨_,hw'⟩ := l.segment_walk ω (i+1)
  exact matches_all hw (matches_start hw' (l.height ω (lt_add_one _))
    (fun _ _ => l.follows)) (fun _ _ => l.follows)

theorem steps (ω : Inputs) (t : ℤ) : |l.site ω (t+1)-l.site ω t| ≤ 1 := by
  obtain ⟨i,hl,hu⟩ := l.covers_exists ω t
  obtain ⟨_,hw⟩ := l.segment_walk ω i
  apply (matched_cost hw (l.matched ω i)).1
  · exact after_mono (b := .site t 0) hl
  have := Sharp.before_after (l.start ω (i+1))
  omega

theorem matches_path (ω : Inputs) :
    ∀ v ∈ c.node l.P 0 ω :: l.path ω, Matches (l.site ω) v := by
  simpa only [trace_eq,origin_zero,shift_zero,Vertex.shift_zero,
    show (fun v : Vertex => v) = id by rfl,List.map_id] using l.matched ω 0

end Link

end
end KPZ.Recovery
