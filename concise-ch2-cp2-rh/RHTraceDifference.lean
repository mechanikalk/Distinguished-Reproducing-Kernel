import RHProjectorWord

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

variable {H J N : (X × X) → (X × X) → Prop}

/-- A trace difference is evaluated on the three inputs of the original
    trace. No choice of a global representative of the operator is made. -/
def CarrierDiff (Q : X → X → Prop) (S T : (X × X) → (X × X) → Prop)
    (U V : X × X) :=
  ∃ B C, S U B ∧ T U C ∧ IntrinsicSum Q C.1 V.1 B.1 ∧ IntrinsicSum Q C.2 V.2 B.2

theorem carrier_diff_trace (w : rw_marked Q e o f M D P)
    (split : ∀ U V, R U V → CarrierDiff Q S H U V)
    (axis : ∀ U V, H U V → Aligned Q e V.1) (tr : CarrierTrace Q e o f R t) :
    ∃ a b, CarrierTrace Q e o f S a ∧ CarrierTrace Q e o f H b ∧ IntrinsicSum Q b t a := by
  obtain ⟨U,V,W,i,j,l,hu,hv,hw,ru,vi,wj,ij,ul⟩ := tr
  obtain ⟨A,B,ha,hb,bu,_⟩ := split _ _ hu
  obtain ⟨C,E,hc,he,_,ev⟩ := split _ _ hv
  obtain ⟨F,G,hf,hg,_,gw⟩ := split _ _ hw
  obtain ⟨m,em,_⟩ := ap_total w E.2 e
  obtain ⟨n,gn,_⟩ := ap_total w G.2 f
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,mi⟩ := add m i
  obtain ⟨q,nj⟩ := add n j
  obtain ⟨r,mn⟩ := add m n
  obtain ⟨s,rl⟩ := add r l
  obtain ⟨a,br⟩ := add B.1 r
  obtain ⟨b,as'⟩ := add A.1 s
  have rb := axis _ _ hb
  exact ⟨b,a,⟨A,C,F,p,q,s,ha,hc,hf,an_sum_axis w rb ru bu,
    ap_add w em vi ev mi,ap_add w gn wj gw nj,raq_medial w mn ij mi nj rl,as'⟩,
    ⟨B,E,G,m,n,r,hb,he,hg,rb,em,gn,mn,br⟩,raq_medial w bu rl br ul as'⟩

theorem carrier_diff_after (w : rw_marked Q e o f M D P)
    (split : ∀ U V, R U V → CarrierDiff Q S H U V)
    (axis : ∀ U V, H U V → Aligned Q e V.1)
    (tr : CarrierTrace Q e o f (Chain J R) t) :
    ∃ a b, CarrierTrace Q e o f (Chain J S) a ∧ CarrierTrace Q e o f (Chain J H) b ∧
      IntrinsicSum Q b t a := by
  refine carrier_diff_trace w ?_ ?_ tr
  · rintro U V ⟨B,jb,r⟩
    obtain ⟨C,E,sc,he,ev,ev'⟩ := split _ _ r
    exact ⟨C,E,⟨B,jb,sc⟩,⟨B,jb,he⟩,ev,ev'⟩
  rintro _ _ ⟨_,_,h⟩
  exact axis _ _ h

/-- Compose a pointwise subtraction with an additive map. -/
theorem carrier_diff_before (w : rw_marked Q e o f M D P)
    (split : ∀ U V, R U V → CarrierDiff Q S H U V)
    (axis : ∀ U V, H U V → Aligned Q e V.1)
    (all : hs_defined Q e J) (out : ∀ U V, J U V → Aligned Q e V.1)
    (linear : ∀ {U V B C E F : X × X}, J U V → J B C →
      IntrinsicSum Q U.1 B.1 E.1 → IntrinsicSum Q U.2 B.2 E.2 →
      IntrinsicSum Q V.1 C.1 F.1 → IntrinsicSum Q V.2 C.2 F.2 → J E F)
    (tr : CarrierTrace Q e o f (Chain R J) t) :
    ∃ a b, CarrierTrace Q e o f (Chain S J) a ∧ CarrierTrace Q e o f (Chain H J) b ∧
      IntrinsicSum Q b t a := by
  refine carrier_diff_trace w ?_ ?_ tr
  · rintro U V ⟨B,r,jb⟩
    obtain ⟨C,E,sc,he,eb,eb'⟩ := split _ _ r
    obtain ⟨G,jg⟩ := all E (axis _ _ he)
    obtain ⟨a,gv⟩ := (an_group w).reversible.toProbeSum.total G.1 V.1
    obtain ⟨b,gv'⟩ := (an_group w).reversible.toProbeSum.total G.2 V.2
    exact ⟨(a,b),G,⟨C,sc,linear (E:=C) (F:=(a,b)) jg jb eb eb' gv gv'⟩,
      ⟨E,he,jg⟩,gv,gv'⟩
  rintro _ _ ⟨_,_,h⟩
  exact out _ _ h

theorem carrier_scaled_trace (w : rw_marked Q e o f M D P)
    (scale : ∀ U V, R U V → ∃ C, S U C ∧ hs_smul Q e o i C V)
    (axis : ∀ U V, S U V → Aligned Q e V.1) (tr : CarrierTrace Q e o f R t) :
    ∃ a, CarrierTrace Q e o f S a ∧ am_mul Q e o i a t := by
  obtain ⟨U,V,W,b,c,l,hu,hv,hw,_,vb,wc,bc,ul⟩ := tr
  obtain ⟨A,ha,au⟩ := scale _ _ hu
  obtain ⟨B,hb,bv⟩ := scale _ _ hv
  obtain ⟨C,hc,cw⟩ := scale _ _ hw
  obtain ⟨x,bx,_⟩ := ap_total w B.2 e
  obtain ⟨y,cy,_⟩ := ap_total w C.2 f
  have ri := ad_axis w au.1
  obtain ⟨_,ix,_⟩ := am_total w ri x
  obtain ⟨_,iy,_⟩ := am_total w ri y
  have ib := am_move w ix am_refl am_refl (ap_unique w (ap_linear w bx bv.2 ix) vb)
  have ic := am_move w iy am_refl am_refl (ap_unique w (ap_linear w cy cw.2 iy) wc)
  have g := an_group w
  obtain ⟨z,xy⟩ := g.reversible.toProbeSum.total x y
  obtain ⟨a,az⟩ := g.reversible.toProbeSum.total A.1 z
  obtain ⟨_,iz,_⟩ := am_total w ri z
  obtain ⟨_,ia,_⟩ := am_total w ri a
  have il := am_move w iz am_refl am_refl (g.single (ag_distrib w xy ib ic iz) bc)
  exact ⟨a,⟨A,B,C,x,y,z,ha,hb,hc,axis _ _ ha,bx,cy,xy,az⟩,
    am_move w ia am_refl am_refl (g.single (ag_distrib w az au.1 il ia) ul)⟩

#print axioms CarrierDiff
#print axioms carrier_diff_trace
#print axioms carrier_diff_after
#print axioms carrier_diff_before
#print axioms carrier_scaled_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
