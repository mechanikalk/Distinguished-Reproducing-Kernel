import NativeCompleteBook

/-! Reverse each projection using the unit cross factor. The diagonal multipliers stay on the left throughout. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {h : X}

theorem unit_projection (p : Spine Q e f o) (a : Anchor Q e)
    (xy : Projective.form Q e true x y e) (yy : Projective.form Q e true y y h) :
    RowProjection Q e f o x y u v ↔ Times Q e f h v u := by
  apply (projection_eq p a xy yy).trans
  constructor
  · rintro ⟨_,l,r⟩
    exact p.incidence.rays.single l (p.unit_left (product_axes l).2) ▸ r
  intro r
  exact ⟨_,p.unit_left (product_axis r),r⟩

theorem start_projection (p : Spine Q e f o) (a : Anchor Q e)
    (two : Plus Q e f e e h) (nx : Normal Q x) :
    BackProjection Q e f o o x u z ↔ Times Q e f h z u := by
  have first (v : X) := unit_projection (u:=u) (v:=v) p a (p.origin_form x) (normal_form p a nx two)
  have last (v : X) := unit_projection (u:=v) (v:=z) p a (form_origin p x) (p.origin_form o)
  constructor
  · rintro ⟨v,r,s⟩
    have eq := (last v).mp s
    exact p.incidence.rays.single eq (p.unit_left (product_axes eq).2) ▸ (first v).mp r
  intro r
  exact ⟨z,(first z).mpr r,(last z).mpr (p.unit_left (product_axes r).2)⟩

theorem normal_projection (p : Spine Q e f o) (a : Anchor Q e) (two : Plus Q e f e e h)
    (nx : Normal Q x) (ny : Normal Q y) (perp : Same Q x o y) :
    BackProjection Q e f o x y u z ↔ ∃ v, Times Q e f h v u ∧ Times Q e f h z v := by
  have yx := silent_pair p (x:=y) (y:=x) (fun k rk hit => p.origin k ((perp k rk).mpr hit))
  exact exists_congr fun _ => and_congr
    (unit_projection p a (zero_form p (square_zero_flip p yx)) (normal_form p a ny two))
    (unit_projection p a (zero_form p yx) (normal_form p a nx two))

theorem exhaustion_factors (p : Spine Q e f o) (a : Anchor Q e) (two : Plus Q e f e e h) :
    Exhaustion Q e f o t ↔ ∃ v w, Times Q e f h v t ∧ Times Q e f h w v ∧ Times Q e f h e w := by
  refine (full_walk_iff p (fun _ b => normal_live p b)).trans ?_
  constructor
  · rintro ⟨x,y,v,nx,ny,r,l,k⟩
    obtain ⟨w,i,j⟩ := (normal_projection p a two nx ny r).mp k
    exact ⟨v,w,(start_projection p a two nx).mp l,i,j⟩
  rintro ⟨v,w,k,i,j⟩
  obtain ⟨ne,nf,r⟩ := normal_axes p a
  exact ⟨_,_,v,ne,nf,r,(start_projection p a two ne).mpr k,
    (normal_projection p a two ne nf r).mpr ⟨w,i,j⟩⟩

theorem exhaustion_exists (p : Spine Q e f o) (a : Anchor Q e) :
    ∃ t, Exhaustion Q e f o t := by
  obtain ⟨_,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  obtain ⟨_,step⟩ := p.product two.1 two.1
  obtain ⟨_,last⟩ := p.product two.1 (product_axis step)
  exact ⟨_,(exhaustion_factors p a two).mpr ⟨_,_,last,step,p.unit_right two.1⟩⟩

theorem exhaustion_rigid (p : Spine Q e f o) (a : Anchor Q e) (g : Exhaustion Q e f o t) :
    Radial Q e t ∧ ¬ Origin Q t ∧ ∀ u, Exhaustion Q e f o u → u=t := by
  obtain ⟨_,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  have live := compact_live p a (p.unit_form two)
  obtain ⟨_,_,last,step,first⟩ := (exhaustion_factors p a two).mp g
  have nw := p.product_nonzero live p.unit first
  refine ⟨product_axis last,p.product_nonzero live (p.product_nonzero live nw step) last,?_⟩
  intro u other
  obtain ⟨_,_,l,s,r⟩ := (exhaustion_factors p a two).mp other
  obtain rfl := p.incidence.rays.single r first
  obtain rfl := p.incidence.rays.single s step
  exact p.incidence.rays.single l last

#print axioms unit_projection
#print axioms start_projection
#print axioms normal_projection
#print axioms exhaustion_factors
#print axioms exhaustion_exists
#print axioms exhaustion_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
