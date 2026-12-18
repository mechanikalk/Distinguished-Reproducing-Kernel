import RHProjectorPair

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

theorem carrier_trace_map (move : ∀ U V, R U V → S U V) (h : CarrierTrace Q e o f R t) :
    CarrierTrace Q e o f S t := by
  obtain ⟨U,V,W,b,c,l,u,v,z,rest⟩ := h
  exact ⟨U,V,W,b,c,l,move _ _ u,move _ _ v,move _ _ z,rest⟩

theorem carrier_trace_assoc :
    CarrierTrace Q e o f (Chain R (Chain S H)) t ↔
      CarrierTrace Q e o f (Chain (Chain R S) H) t := by
  constructor
  · apply carrier_trace_map
    rintro U V ⟨A,u,B,v,h⟩
    exact ⟨B,⟨A,u,v⟩,h⟩
  apply carrier_trace_map
  rintro U V ⟨B,⟨A,u,v⟩,h⟩
  exact ⟨A,u,B,v,h⟩

theorem projector_four (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ab : OutgoingRatio Q e o (hs_form Q e o sign) A B x)
    (ba : OutgoingRatio Q e o (hs_form Q e o sign) B A y)
    (xy : am_mul Q e o x y a) (aa : am_mul Q e o a a b) :
    let R := Chain (Projector Q e o sign A) (Projector Q e o sign B)
    let S := Chain (Projector Q e o sign B) (Projector Q e o sign A)
    (∀ t, CarrierTrace Q e o f (Chain R R) t ↔ t = b) ∧
    (∀ t, CarrierTrace Q e o f (Chain R S) t ↔ t = a) := by
  have vertex {U V : X × X} {v : X}
      (edge : OutgoingRatio Q e o (hs_form Q e o sign) U V v) :
      OutgoingRatio Q e o (hs_form Q e o sign) U U e := by
    obtain ⟨d,_,uu,_,nd,_⟩ := edge
    exact ⟨d,d,uu,uu,nd,am_one_left⟩
  have rx := gram_entry_axis w ab
  have start := dyad_seed w ab
  constructor
  · intro t
    obtain ⟨_,ax,_⟩ := am_total w (ad_axis w aa) x
    exact carrier_trace_assoc.trans (dyad_close w pin
      (dyad_next w (dyad_next w (dyad_next w start ba xy) ab ax) ba (am_compose w ax xy aa)))
  intro t
  exact carrier_trace_assoc.trans (dyad_close w pin
    (dyad_next w (dyad_next w (dyad_next w start (vertex ba) (am_one_right w rx)) ba xy)
      (vertex ab) (am_one_right w (ad_axis w aa))))

theorem projector_pair_add (w : rw_marked Q e o f M D P)
    (one : Chain (Projector Q e o sign A) (Projector Q e o sign B) U V)
    (two : Chain (Projector Q e o sign A) (Projector Q e o sign B) C E)
    (uc : IntrinsicSum Q U.1 C.1 F.1) (uc' : IntrinsicSum Q U.2 C.2 F.2)
    (ve : IntrinsicSum Q V.1 E.1 G.1) (ve' : IntrinsicSum Q V.2 E.2 G.2) :
    Chain (Projector Q e o sign A) (Projector Q e o sign B) F G := by
  obtain ⟨X',u,v⟩ := one
  obtain ⟨Y',c,e'⟩ := two
  obtain ⟨a,xy⟩ := (an_group w).reversible.toProbeSum.total X'.1 Y'.1
  obtain ⟨b,xy'⟩ := (an_group w).reversible.toProbeSum.total X'.2 Y'.2
  exact ⟨(a,b),projector_add w u c uc uc' xy xy',projector_add w v e' xy xy' ve ve'⟩

theorem projector_pair_out (w : rw_marked Q e o f M D P)
    (h : Chain (Projector Q e o sign A) (Projector Q e o sign B) U V) :
    Aligned Q e V.1 := by
  obtain ⟨_,_,p⟩ := h
  exact projector_out w p

theorem projector_pair_defined (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A A a) (na : ¬ SameRow Q a o)
    (bb : hs_form Q e o sign B B b) (nb : ¬ SameRow Q b o) :
    hs_defined Q e (Chain (Projector Q e o sign A) (Projector Q e o sign B)) := by
  intro U ru
  obtain ⟨V,v⟩ := projector_axes w aa na U ru
  obtain ⟨W,z⟩ := projector_axes w bb nb V (projector_out w v)
  exact ⟨W,V,v,z⟩

#print axioms carrier_trace_map
#print axioms carrier_trace_assoc
#print axioms projector_four
#print axioms projector_pair_add
#print axioms projector_pair_out
#print axioms projector_pair_defined
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
