import RHWindowEnds

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- The prime norm is at least two. Taking a positive square root,
    subtracting one and squaring preserve the comparison. -/
theorem window_floor (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (scale : RadiusScale Q e o α β γ μ)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pb : ro_positive Q e o b) (bb : am_mul Q e o b b n)
    (ex : IntrinsicSum Q e x b) (xx : am_mul Q e o x x g) :
    WindowLe Q e o γ g := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨two,ea,root,aa,pa,pr,_⟩ := scale
  obtain ⟨_,pt,ct⟩ := gaussian_norm w hi hp.1
  have pos := endpoint_positive w hp.2.1 pn
  obtain ⟨j,hj,je⟩ := (rc_cases (count_move w ct (norm_unique w pt pn))).resolve_left pos.2
  have atLeast : WindowLe Q e o μ n := by
    rcases rc_cases hj with jo|⟨r,hr,re⟩
    · exact False.elim ((powers_norm w hi hp pn).1 (am_rev ((rc_add_zero w jo).mp (an_swap w je))))
    exact ⟨r,roc_nonnegative w hr,an_swap w (az_rotate w re two je)⟩
  obtain ⟨r,rp,ur⟩ := atLeast
  obtain ⟨d,bd⟩ := group.reversible.onto β b
  obtain ⟨_,sum⟩ := total b β
  have sp := ro_rise w pb.1 pr sum
  have pd := ro_quot w sp.1 rp sp.2 (powers_difference w bb root bd sum ur)
  obtain ⟨_,ad⟩ := total α d
  have ax := (ag_rows w am_refl am_refl (group.cancel (az_rotate w ea ad bd) ex am_refl)).mp ad
  obtain ⟨_,xa⟩ := total x α
  obtain ⟨y,cy⟩ := group.reversible.onto γ g
  exact ⟨y,ro_product w pd (ro_add w (ro_add w pa.1 pd ax) pa.1 xa)
    (powers_difference w xx aa ax xa cy),cy⟩

/-- This lower bound holds for every prime band without passing to a limit. -/
theorem window_minimum (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (scale : RadiusScale Q e o α β γ μ)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s) (dn : NormAt Q e o d m) (band : PrimeBand Q e o n s) :
    Critical Q e o s ∧ WindowLe Q e o γ m := by
  obtain ⟨b,l,v,g,h,_,_,pb,bb,dbl,ne,low,high,ex,xx,_⟩ := window_frame w hi hp pn
  obtain ⟨line,gm,_⟩ :=
    (window_iff w (powers_norm w hi hp pn).1 pb bb dbl ne low high sa ad dn).mp band
  exact ⟨line,window_trans w (window_floor w hi scale hp pn pb bb ex xx) gm⟩

#print axioms window_floor
#print axioms window_minimum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
