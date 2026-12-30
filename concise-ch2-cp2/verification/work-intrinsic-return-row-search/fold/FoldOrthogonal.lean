import FoldAdjoint
import SignedExactQuiet
import SignedExactSentence
import UnitCarry

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q : X → X → Prop} {e o f : X} {K L : X → X → X → Prop}

variable {x y z a b c r t : X}

/-- A transverse direction gives an actual zero pairing with the
    reference. Two rows agree at one probe and differ at a second. -/
theorem hs_local_cross (full : hs_exact_exchange Q e o) :
    ∃ y t u, y≠o ∧ ap_value Q e o e y o ∧ Q e t ∧ Q y t ∧ Q y u ∧ ¬ Q e u := by
  obtain ⟨s,b,away⟩ := hs_exact_local_iff.mp full
  obtain ⟨_,_,access,_,_⟩ := hs_exact_local_base s
  obtain ⟨sym,zero,ax,turn,_,_,G,g,oe⟩ := s
  have focus : hs_focus Q e o := ⟨sym,zero,access,turn,G,e,b,g,oe,away⟩
  obtain ⟨y,_,_,_,quiet,miss⟩ := hs_focus_second focus ax
  have ne : y≠o := fun eq => miss (eq.symm ▸ hs_axis_zero zero e)
  have live : ¬ Origin Q y := fun z => miss (hs_axis_zero z e)
  obtain ⟨u,yu,hit⟩ := hs_focus_axial focus ax live
  have quiet' {z : X} (yz : Aligned Q y z) (ez : Q e z) : False := by
    obtain ⟨v,yv,ev⟩ := rw_hit sym (rw_line.mpr yz) ez
    exact quiet v yv ev
  obtain ⟨t,et,yt⟩ := hs_focus_meet focus miss
  refine ⟨y,t,u,ne,⟨hs_axis_zero zero e,?_⟩,et,yt,hit,quiet' yu⟩
  intro i z m
  refine ⟨fun ez => (quiet' ?_ ez).elim,fun h => (zero i h).elim⟩
  rcases m with ⟨_,zo⟩|⟨_,_,p,_,yz⟩
  · exact am_along (hs_axis_zero zero y) (am_rev zo)
  exact (p.1.2.2 yz y).mp am_unit

/-- An incidence pattern using two rows and two probes, or simply a
    nonblank orthogonal pair, is necessary and sufficient. -/
theorem hs_local_orthogonal (s : hs_exact_local Q e o) :
    (hs_exact_exchange Q e o ↔ ∃ x y, x≠o ∧ y≠o ∧ ap_value Q e o x y o) ∧
    (hs_exact_exchange Q e o ↔ ∃ x y t u, Q x t ∧ Q y t ∧ Q y u ∧ ¬ Q x u) := by
  obtain ⟨pin,off,access,_,_⟩ := hs_exact_local_base s
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro full
    obtain ⟨y,_,_,ne,p,_⟩ := hs_local_cross full
    exact ⟨e,y,fun eq => off (eq.symm ▸ hs_col_blank s.2.1),ne,p⟩
  · rintro ⟨x,y,nx,ny,p⟩
    apply hs_exact_local_iff.mpr
    refine ⟨s,?_⟩
    rcases hs_exact_local_decide s x with ex|miss
    · rcases hs_exact_local_decide s y with ey|miss
      · rcases access ey with row|⟨H,J,h,hy⟩
        · exact (ny ((pin y).mp (hs_axis_zero (Q := Q) (o := y)
            (fun t hit => s.2.1 t ((row t).mpr hit))))).elim
        obtain ⟨a,ax⟩ := h.2.1.2.1 x
        have ao := hs_local_unique s (hs_local_pull s ex h hy ax) p
        exact (nx ((pin x).mp fun k => (h.2.1.2.2 ax k).mp ((pin a).mpr ao k))).elim
      exact ⟨y,miss⟩
    exact ⟨x,miss⟩
  · intro full
    obtain ⟨y,t,u,_,_,et,yt,yu,miss⟩ := hs_local_cross full
    exact ⟨e,y,t,u,et,yt,yu,miss⟩
  rintro ⟨x,y,t,u,xt,yt,yu,miss⟩
  exact (hs_local_branch s).mpr ⟨x,y,t,xt,yt,fun eq => miss (eq.symm ▸ yu)⟩

/-- Each proposed pairing is stable under double negation.
    Recover each contact separately using its decision proof. -/
theorem hs_local_stable (s : hs_exact_local Q e o)
    (nn : ¬ ¬ ap_value Q e o x y a) : ap_value Q e o x y a := by
  obtain ⟨_,_,_,read⟩ := hs_local_contact s
  refine ⟨(hs_exact_local_decide s a).resolve_right (fun no => nn fun p => no p.1),?_⟩
  intro t b m
  exact ⟨fun h => (read a t).2.resolve_right (fun no => nn fun p => no ((p.2 m).mp h)),
    fun h => (read x b).2.resolve_right (fun no => nn fun p => no ((p.2 m).mpr h))⟩

theorem hs_local_slice_pairing (h : hs_exact_exchange Q e o) {Z : Prop} (nn : ¬ ¬ Z) :
    let Y := {x // Aligned Q e x ∨ Z}
    let R := hs_exact_slice Q e Z
    ∃ a b : Y, a.val=e ∧ b.val=o ∧ hs_exact_local R a b ∧
      (∀ x y z : Y, ap_value R a b x y z ↔ ap_value Q e o x.val y.val z.val) ∧
      ((∃ x y : Y, x≠b ∧ y≠b ∧ ap_value R a b x y b) ↔ Z) := by
  intro Y R
  obtain ⟨a,b,s,ae,bo⟩ := hs_exact_slice_local h nn
  have base := (hs_exact_local_iff.mp h).1
  refine ⟨a,b,ae,bo,s,?_,(hs_local_orthogonal s).1.symm.trans ?_⟩
  · intro x y z
    have lift (u : Z) : ap_value R a b x y z ↔ ap_value Q e o x.val y.val z.val :=
      un_value (hs_exact_slice_full (Q := Q) (e := e) u) ae bo
        (a := x) (b := y) (c := z) rfl rfl rfl
    exact ⟨fun p => hs_local_stable base (fun no => nn fun u => no ((lift u).mp p)),
      fun q => hs_local_stable s (fun no => nn fun u => no ((lift u).mpr q))⟩
  constructor
  · intro full
    exact (hs_exact_slice_truth h Z).mp (hs_exact_exchange_datum.mpr ⟨a,b,full⟩)
  intro z
  obtain ⟨p,miss⟩ := (hs_exact_local_iff.mp h).2
  refine hs_exact_local_iff.mpr ⟨s,⟨p,.inr z⟩,?_⟩
  intro ax
  have d := hs_exact_slice_full (Q := Q) (e := e) z
  have pp : (⟨p,.inr z⟩ : Y).val=p := rfl
  exact miss ((ir_aligned d ae pp).mp ax)

#print axioms hs_local_cross
#print axioms hs_local_orthogonal
#print axioms hs_local_stable
#print axioms hs_local_slice_pairing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
