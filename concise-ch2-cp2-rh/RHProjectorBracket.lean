import RHProjectionFour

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

/-- Composition uses the first projection and then the second. Thus the
    first term below is P_A P_B and the second is P_B P_A. -/
def ProjectorBracket (Q : X → X → Prop) (e o : X) (sign : Bool) (A B : X × X) :=
  CarrierDiff Q (Chain (Projector Q e o sign B) (Projector Q e o sign A))
    (Chain (Projector Q e o sign A) (Projector Q e o sign B))

theorem bracket_axis (w : rw_marked Q e o f M D P)
    (h : ProjectorBracket Q e o sign A B U V) : Aligned Q e V.1 := by
  obtain ⟨_,_,p,q,s,_⟩ := h
  exact az_diff_axis w (projector_pair_out w q) (projector_pair_out w p) s

theorem bracket_total (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A A a) (na : ¬ SameRow Q a o)
    (bb : hs_form Q e o sign B B b) (nb : ¬ SameRow Q b o) :
    hs_defined Q e (ProjectorBracket Q e o sign A B) := by
  intro U ru
  obtain ⟨C,c⟩ := projector_pair_defined w bb nb aa na U ru
  obtain ⟨E,g⟩ := projector_pair_defined w aa na bb nb U ru
  obtain ⟨x,u⟩ := (an_group w).reversible.onto E.1 C.1
  obtain ⟨y,v⟩ := (an_group w).reversible.onto E.2 C.2
  exact ⟨(x,y),C,E,c,g,u,v⟩

theorem bracket_trace_total (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A A a) (na : ¬ SameRow Q a o)
    (bb : hs_form Q e o sign B B b) (nb : ¬ SameRow Q b o) :
    let R := ProjectorBracket Q e o sign A B
    ∃ t, CarrierTrace Q e o f (Chain R R) t := by
  have all := bracket_total w aa na bb nb
  apply carrier_trace_total w
  · intro U ru
    obtain ⟨V,h⟩ := all U ru
    obtain ⟨W,g⟩ := all V (bracket_axis w h)
    exact ⟨W,V,h,g⟩
  rintro _ _ ⟨_,_,h⟩
  exact bracket_axis w h

theorem bracket_split (w : rw_marked Q e o f M D P)
    (cc : hs_form Q e o sign C C c) (nc : ¬ SameRow Q c o)
    (zz : hs_form Q e o sign Z Z d) (nz : ¬ SameRow Q d o)
    (tr : CarrierTrace Q e o f (Chain (ProjectorBracket Q e o sign A B)
      (Chain (Projector Q e o sign C) (Projector Q e o sign Z))) t) :
    let J := Chain (Projector Q e o sign C) (Projector Q e o sign Z)
    ∃ a b, CarrierTrace Q e o f (Chain (Chain (Projector Q e o sign B) (Projector Q e o sign A)) J) a ∧
      CarrierTrace Q e o f (Chain (Chain (Projector Q e o sign A) (Projector Q e o sign B)) J) b ∧
      IntrinsicSum Q b t a :=
  carrier_diff_before w (fun _ _ h => h) (fun _ _ => projector_pair_out w)
    (projector_pair_defined w cc nc zz nz) (fun _ _ => projector_pair_out w)
    (fun h g => projector_pair_add w h g) tr

/-- Trace of the square, in addition-only form: 2η + t = 2η².
    Orthogonal and coincident lines are included. -/
theorem commutator_square (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pair : GramCross Q e o sign A B B A a) (sq : am_mul Q e o a a b)
    (tr : CarrierTrace Q e o f (Chain (ProjectorBracket Q e o sign A B)
      (ProjectorBracket Q e o sign A B)) t) :
    ∃ c d, IntrinsicSum Q a a c ∧ IntrinsicSum Q b b d ∧ IntrinsicSum Q c t d := by
  have save := pair
  obtain ⟨_,_,_,_,_,_,aa,bb,_,_,_,dc,nl,_⟩ := save
  have na := fun z => nl ((am_zero w dc).mpr (.inl z))
  have nb := fun z => nl ((am_zero w dc).mpr (.inr z))
  have ra := (hs_args w aa).1
  have rb := (hs_args w bb).1
  obtain ⟨x,h⟩ := gram_ratio_total (A:=A) (B:=B) w sign ra rb
    (fun z => na (hs_unique w aa z))
  obtain ⟨y,g⟩ := gram_ratio_total (A:=B) (B:=A) w sign rb ra
    (fun z => nb (hs_unique w bb z))
  have xy := gram_pair_product w h g pair
  obtain ⟨rr,rs⟩ := projector_four w pin h g xy sq
  obtain ⟨ss,sr⟩ := projector_four w pin g h (aq_comm w xy (gram_entry_axis w g)) sq
  obtain ⟨p,q,first,second,qt⟩ := carrier_diff_after w
    (S:=Chain (Projector Q e o sign B) (Projector Q e o sign A))
    (H:=Chain (Projector Q e o sign A) (Projector Q e o sign B))
    (fun _ _ h => h) (fun _ _ => projector_pair_out w) tr
  obtain ⟨_,_,u,v,z⟩ := bracket_split w bb nb aa na first
  obtain ⟨_,_,m,n,l⟩ := bracket_split w aa na bb nb second
  have ap : IntrinsicSum Q a p b :=
    (ag_rows w (by cases (rs _).mp v; exact am_refl) am_refl (by cases (ss _).mp u; exact am_refl)).mp z
  have bq : IntrinsicSum Q b q a :=
    (ag_rows w (by cases (rr _).mp n; exact am_refl) am_refl (by cases (sr _).mp m; exact am_refl)).mp l
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,ac⟩ := add a a
  obtain ⟨d,bd⟩ := add b b
  obtain ⟨r,aq⟩ := add a q
  have rt := defect_assoc w aq qt ap
  have rb' := defect_assoc w aq (an_swap w bq) ac
  exact ⟨c,d,ac,bd,defect_assoc w (an_swap w rb') rt bd⟩

#print axioms ProjectorBracket
#print axioms bracket_axis
#print axioms bracket_total
#print axioms bracket_trace_total
#print axioms bracket_split
#print axioms commutator_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
