import RHReadingSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Split
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

/-- Any recovered pair of tables gives every nonblank point a
    contact on its own line, even on the face without a unit loop. -/
theorem on_line {X : Type} {Q : X → X → Prop} {e x : X} {K L : X → X → X → Prop}
    (s : rax_solution Q e K L) (live : ¬ Origin Q x) :
    ∃ u, Aligned Q x u ∧ Q x u := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨_,_,_,⟨sym,zero,level,rot,fe,slide,oe,_,_⟩,closed⟩ := hs_frame_supply w
  obtain ⟨k,ek,ke⟩ : ∃ k, Aligned Q e k ∧ Q k e := by
    rcases level with ee|⟨n,no,ne⟩
    · exact ⟨e,am_unit,ee⟩
    have en := hs_slide_opposite w rot fe zero slide oe no
    exact ⟨n,((an_map w).1.1.2.2 en e).mp am_unit,ne⟩
  obtain ⟨a,V,g,xa,ea⟩ := rs_turns w zero x
  have na : ¬ Origin Q a := fun z => live ((g.origin xa).mpr z)
  obtain ⟨_,_,m,ea'⟩ := (hs_closure_axes zero sym closed ea).resolve_left
    (fun oa => na (fun t at' => zero t ((oa t).mpr at')))
  have p := am_exact w m
  obtain ⟨t,kt⟩ := p.2.1.1 k
  have line := total_aligned_flip ((p.1.2.2 ea' t).mp
    (total_aligned_flip ((p.2.1.2.2 kt e).mp ek)))
  obtain ⟨u,ut⟩ := g.right t
  exact ⟨u,(ir_aligned g xa ut).mpr line,
    (g.edge xa ut).mpr ((p.2.2 ea' kt).mp (sym _ _ ke))⟩

open Concise.FieldModel.Euclid (Complex)

/-- A new choice of mark cannot repair an isotropic direction. -/
theorem no_mark (e : Pt Complex) : ¬ ∃ K L, rax_solution bilinear e K L := by
  rintro ⟨_,_,s⟩
  obtain ⟨i,sq⟩ := squares (-𝟙)
  obtain ⟨x,hit,miss⟩ := isotropic i sq
  obtain ⟨u,line,contact⟩ := on_line (x := x) s (fun z => z pe hit)
  exact miss u line contact

theorem no_datum : ¬ Concise.ContactInput.datum (bilinear (F := Complex)) := by
  intro d
  obtain ⟨e,K,L,s,_⟩ := hs_exact_criterion.mp d
  exact no_mark e ⟨K,L,s⟩

#print axioms on_line
#print axioms no_mark
#print axioms no_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Split
