import AbcFaceDivisor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k : X}

/-- A single sum supported on three exceeds both kr and 3²r.
    Apply the linear comparison to their combined multiplier. -/
theorem abc_face_growth (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ d t b c n r z u y, IntrinsicSum Q e e d ∧ IntrinsicSum Q d e t ∧
      AbcPoint Q e o e b c n r ∧ am_mul Q e o k r z ∧ Smaller Q e o z c ∧
      am_mul Q e o t t u ∧ am_mul Q e o u r y ∧ Smaller Q e o y c ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p c → CountDvd Q e o p t) := by
  have law := an_group w
  obtain ⟨a,s,_,two,three,_,_,hs,_⟩ := abc_support_example w
  obtain ⟨u,hu,ss⟩ := cd_mul w hs.1 hs.1
  obtain ⟨j,ku⟩ := law.reversible.toProbeSum.total k u
  obtain ⟨d,t,b,c,n,r,x,ee,de,point,jr,xc,support⟩ :=
    abc_linear_support w (count_add w hk hu ku)
  have ad := law.single two ee
  have st := law.single ((ag_rows w ad am_refl am_refl).mp three) de
  have tt := am_move w ss st st am_refl
  obtain ⟨hc,_,_,_,hr,_⟩ := abc_positive w point
  obtain ⟨z,hz,kr⟩ := cd_mul w hk hr
  obtain ⟨y,hy,ur⟩ := cd_mul w hu hr
  have zy := ad_right w law ku kr ur jr
  have zc := (abc_order w hc hz).resolve_left
    (fun cz => read_no_back w xc (within_trans w cz ⟨y,hy,zy⟩))
  have yc := (abc_order w hc hy).resolve_left
    (fun cy => read_no_back w xc (within_trans w cy ⟨z,hz,an_swap w zy⟩))
  exact ⟨d,t,b,c,n,r,z,u,y,ee,de,point,kr,zc,tt,ur,yc,support⟩

#print axioms abc_face_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
