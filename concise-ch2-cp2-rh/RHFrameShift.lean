import Response

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- The marked contact bit picks the addition or the reflected
    addition graph. Neither graph names an origin or a displacement. -/
def FrameShift (Q : X → X → Prop) (e x y : X) :=
  (¬ Q e e ∧ IntrinsicSum Q x e y) ∨ (Q e e ∧ IntrinsicSum Q x y e)

theorem frame_context (fr : sgl_frame Q e o M) : cf_frame Q e o M :=
  oc_forward (cpx_marked.mp (ent_marked.mp (sgl_exact.mp fr)))

/-- Transpose the probe itself to swap the two inputs exactly. -/
theorem frame_swap (h : IntrinsicSum Q x y z) : IntrinsicSum Q y x z := by
  obtain ⟨T,p,xyz⟩ := h
  refine ⟨fun a b => T b a,⟨fun a b => p.total b a,?_,?_⟩,xyz⟩
  · intro o zero a
    exact ⟨(p.zero zero a).2,(p.zero zero a).1⟩
  intro k a b c d i j nk ab cd ca db
  exact p.compatible nk cd ab ca db

/-- Adding the marked point is always a parallel shift, regardless
    of which direction the original contact table uses. -/
theorem frame_translate (fr : sgl_frame Q e o M) :
    pmx_map Q (fun x y => IntrinsicSum Q x e y) ∧ IntrinsicSum Q o e e := by
  have law := cf_addition (cf_unmarked (frame_context fr)).2.2.2
  have g := law.reversible
  exact ⟨⟨fun x => g.toProbeSum.total x e,fun y => (g.onto e y).imp (fun _ => frame_swap),
    fun nk xu yv same => g.toProbeSum.compatible nk same ident xu yv⟩,(g.toProbeSum.zero law.origin e).1⟩

/-- The reflected graph also preserves the probe comparisons. -/
theorem frame_reflect (fr : sgl_frame Q e o M) :
    pmx_map Q (fun x y => IntrinsicSum Q x y e) ∧ IntrinsicSum Q o e e := by
  have law := cf_addition (cf_unmarked (frame_context fr)).2.2.2
  have g := law.reversible
  refine ⟨⟨fun x => g.onto x e,fun y => (g.onto y e).imp (fun _ => frame_swap),?_⟩,
    (g.toProbeSum.zero law.origin e).1⟩
  intro k x y u v nk xu yv same
  obtain ⟨t,xv⟩ := g.toProbeSum.total x v
  exact g.back nk xu xv (g.toProbeSum.compatible nk (fun j rj => (same j rj).symm) ident yv xv)

/-- Resolve the contact bit constructively. On the ordinary branch
    compare the opposite of e with e by testing whether e+e is blank. -/
theorem frame_polarity (fr : sgl_frame Q e o M) : Q e e ∨ ¬ Q e e := by
  rcases cf_cases (frame_context fr) with base|loop
  · have seed := cf_of_base base
    have law := cf_addition seed
    obtain ⟨a,ea,qa⟩ := cf_calibrated base
    obtain ⟨t,ee⟩ := law.reversible.toProbeSum.total e e
    rcases (cf_classify seed t).2 with eq|⟨k,tk⟩
    · subst t
      exact .inl ((law.cancel ea ee am_refl e).mp (fr.1 _ _ qa))
    right
    intro self
    have along := ((cf_opposite seed).1.1.2.2 ea e).mp am_unit
    have row := ge_touch along self (fr.1 _ _ qa)
    have live : ¬ Origin Q k := fun z => z _ (fr.1 _ _ tk)
    have same := law.reversible.toProbeSum.compatible live ident (fun j _ => row j) ee ea
    exact law.origin k ((same k (.inl rfl)).mp tk)
  exact .inl loop.1

theorem frame_shift_map (fr : sgl_frame Q e o M) :
    pmx_map Q (FrameShift Q e) ∧ FrameShift Q e o e := by
  rcases frame_polarity fr with loop|off
  · obtain ⟨p,oe⟩ := frame_reflect fr
    have take {x y : X} (h : FrameShift Q e x y) :=
      (h.resolve_left (fun k => k.1 loop)).2
    exact ⟨⟨fun x => (p.1 x).imp (fun _ b => .inr ⟨loop,b⟩),
      fun y => (p.2.1 y).imp (fun _ b => .inr ⟨loop,b⟩),
      fun nk xu yv => p.2.2 nk (take xu) (take yv)⟩,.inr ⟨loop,oe⟩⟩
  obtain ⟨p,oe⟩ := frame_translate fr
  have take {x y : X} (h : FrameShift Q e x y) :=
    (h.resolve_right (fun k => off k.1)).2
  exact ⟨⟨fun x => (p.1 x).imp (fun _ b => .inl ⟨off,b⟩),
    fun y => (p.2.1 y).imp (fun _ b => .inl ⟨off,b⟩),
    fun nk xu yv => p.2.2 nk (take xu) (take yv)⟩,.inl ⟨off,oe⟩⟩

/-- The original shift has the canonical output row at every input.
    On the loop face the translation is read after reversing the input. -/
theorem frame_agree (fr : sgl_frame Q e o M) (xu : M x u) (xy : FrameShift Q e x y) :
    SameRow Q u y := by
  have ctx := frame_context fr
  rcases xy with ⟨off,sum⟩|⟨loop,sum⟩
  · have base := (cf_cases ctx).resolve_right (fun c => off c.1)
    exact cf_translation base xu (frame_swap sum)
  obtain ⟨_,_,turn,seed⟩ := cf_unmarked ctx
  have neg := cf_opposite seed
  have law := cf_addition seed
  obtain ⟨a,xa⟩ := law.reversible.onto x o
  have ax := frame_swap xa
  obtain ⟨v,ae⟩ := law.reversible.toProbeSum.total a e
  obtain ⟨z,xv⟩ := law.reversible.toProbeSum.total x v
  have ez := law.assoc xa ae (law.reversible.toProbeSum.zero law.origin e).1 xv
  have yv := law.cancel sum xv ez
  have shift := cf_loop_base seed turn loop
  have uv := cf_translation shift ⟨x,ax,xu⟩ ((mi_sum fr.1 neg.1).mpr (frame_swap ae))
  exact am_trans ((cf_rows seed neg).mp uv) (am_rev yv)

/-- Every admissible frame can use exactly this displacement while
    retaining its original axis and transverse turn. -/
theorem frame_shift (fr : sgl_frame Q e o M) : sgl_frame Q e o (FrameShift Q e) := by
  obtain ⟨shift,oe⟩ := frame_shift_map fr
  obtain ⟨f,D,quiet,turn,fe,ret,split⟩ := fr.2.2.2.2
  refine ⟨fr.1,shift,oe,fr.2.2.2.1,f,D,quiet,turn,fe,ret,?_⟩
  intro x y xy
  obtain ⟨u,xu⟩ := fr.2.1.1 x
  have row := frame_agree fr xu xy
  rcases split x u xu with ⟨t,rt,ut⟩|⟨xe,axis|⟨t,a,V,rt,ut,v,xa,ra⟩⟩
  · exact .inl ⟨t,rt,(row t).mp ut⟩
  · exact .inr ⟨xe,.inl axis⟩
  exact .inr ⟨xe,.inr ⟨t,a,V,rt,(row t).mp ut,v,xa,ra⟩⟩

#print axioms FrameShift
#print axioms frame_context
#print axioms frame_swap
#print axioms frame_translate
#print axioms frame_reflect
#print axioms frame_polarity
#print axioms frame_shift_map
#print axioms frame_agree
#print axioms frame_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
