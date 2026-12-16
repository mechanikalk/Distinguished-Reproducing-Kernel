import NativePolarFoundations
import NativePolarSelection

/-! Carry the thirty earlier interpreted propositions on the recovered
history. The archive extension fixes its own added registers. The
point and arithmetic conclusions also hold on this extension. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13000
namespace Concise.NativeIncidenceDiagram
open NativeRelationSelection (orthogonal)
open NativeIncidenceClaims (fullBits)
variable {X I : Type} {k j : X → X → X} {cells : I → X → X}
  {d : Description X} {p : Nat → PointState X (Book.Bank I)}

theorem Solves.runs (h : Solves k j cells d p) :
    Runs k j (p 0).cell d.relation d.report d.firstSign d.nextSign p := by
  have hm := h.fits.decoded.1
  obtain ⟨⟨r⟩,hr,_,hk,hj,hp⟩ := h
  have l : Relabel (@orthogonal 2) d.relation := hm ▸ r
  exact ⟨hr,(calibrates_iff l).mpr hk.1,fun _ _ => rfl,hk,hj,hp⟩

/-- Every input cell follows the same trajectory it would follow on
its own, with the two observations held fixed. -/
theorem Solves.original (h : Solves k j cells d p) :
    Runs k j cells d.relation d.report d.firstSign d.nextSign (fun n => Book.project (p n)) := by
  have hr := h.runs
  refine ⟨hr.1,hr.2.1,h.2.2.1.2.2.1,Book.project_step hr.2.2.2.1,
    Book.project_step hr.2.2.2.2.1,fun n => ?_⟩
  obtain ⟨s,w,hs⟩ := hr.2.2.2.2.2 n
  exact ⟨s,w,Book.project_step hs⟩

theorem Solves.projects (h : Solves k j cells d p)
    {Q : X → X → Prop} {b : Nat → Bool} {s t : Bool} {q : Nat → PointState X I}
    (g : Runs k j cells Q b s t q) (n : Nat) : Book.project (p n)=q n :=
  congrFun (h.original.unique g).2.2.2.2 n

theorem polar_solution (k j : X → X → X) (cells : I → X → X) :
    Recognizes k j ↔
    ∃ d p, Solves k j cells d p ∧
      (∀ c q, Solves k j cells c q → c=d ∧ q=p) ∧
      d.dimension=2 ∧ d.relation=Incidence k ∧ d.report=fullBits ∧
      (Negative k ↔ d.firstSign=false) ∧ (Negative j ↔ d.nextSign=false) ∧
      Runs k j cells d.relation d.report d.firstSign d.nextSign (fun n => Book.project (p n)) ∧
      ∃ l : Relabel (@orthogonal 2) d.relation, ∀ n,
        Book.Realizes l (p n) ∧ Returns d.relation p n ∧
        Returns d.relation (fun m => Book.project (p m)) n := by
  constructor
  · intro h
    obtain ⟨d,p,hp,hu,hm,hq,hb,l,hh⟩ := (output_solution k j cells).mp ((recognizes_iff _ _).mp h)
    obtain ⟨_,_,_,_,_,hs,ht⟩ := hp.fits.decoded
    exact ⟨d,p,hp,hu,hm,hq,hb,hs,ht,hp.original,l,fun n =>
      ⟨(hh n).1,hp.runs.returns n,hp.original.returns n⟩⟩
  · rintro ⟨_,_,h,_⟩
    exact (recognizes_iff _ _).mpr h.fits.checks

#print axioms Solves.projects
#print axioms polar_solution
end Concise.NativeIncidenceDiagram
