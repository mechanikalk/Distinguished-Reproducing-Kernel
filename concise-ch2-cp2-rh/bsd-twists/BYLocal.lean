import BYPrime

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
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}


theorem by_local_exists
    (supply : BYPrime Q e o i c p) (hk : rc_count Q e o k) :
    ∃ u, BXLocal Q e o c p k u := by
  obtain ⟨critical,_,_,N,z,_,_,_,read,_,_,_,_,Nz,_,_,terms,_⟩ := supply
  rcases critical with bad|good
  · exact ⟨o,.inl ⟨bad,am_refl⟩⟩
  obtain ⟨u,h,walk⟩ := terms.2.2.2.2.1 k hk
  exact ⟨u,.inr ⟨good,N,z,h,read,Nz,walk⟩⟩

theorem by_local_unique (w : rw_marked Q e o f M D P)
    (supply : BYPrime Q e o i c p)
    (left : BXLocal Q e o c p j u) (right : BXLocal Q e o c p k v)
    (jk : SameRow Q j k) : SameRow Q u v := by
  rcases left with ⟨bad,uo⟩|⟨good,A,a,h,one,Aa,first⟩
  · exact am_trans uo (am_rev ((right.resolve_right (fun alt => alt.1 bad)).2))
  obtain ⟨_,B,b,g,two,Bb,second⟩ := right.resolve_left (fun alt => good alt.1)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,single,_⟩ := supply
  have AB := am_trans (am_rev (single A one)) (single B two)
  have ab := an_unique w ((ag_rows w AB am_refl am_refl).mp Aa) Bb
  exact (bx_repeat_unique w first second am_refl ab jk).1

theorem by_local_box (w : rw_marked Q e o f M D P)
    (supply : BYPrime Q e o i c p) (loc : BXLocal Q e o c p k u)
    (block : BXBlock Q e o p k d a x) : Box Q e o u d := by
  obtain ⟨_,_,_,N,z,_,_,_,_,_,_,single,_,Nz,_,_,terms,_⟩ := supply
  rcases loc with ⟨_,uo⟩|⟨_,A,b,g,read,Ab,walk⟩
  · exact ⟨o,rc_null am_refl,⟨d,(bx_block_info w block).1,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1⟩,.inl uo⟩
  have bz := an_unique w Ab ((ag_rows w (single _ read) am_refl am_refl).mp Nz)
  obtain ⟨t,pt,h,hh,⟨s,hs,add⟩,sign⟩ :=
    terms.2.2.2.2.2 k u g (bx_repeat_move w walk am_refl bz am_refl)
  have td := rpow_unique w pt block.2.2.1
  exact ⟨h,hh,⟨s,hs,(ag_rows w am_refl am_refl td).mp add⟩,sign⟩

#print axioms by_local_exists
#print axioms by_local_unique
#print axioms by_local_box
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
