import RHBandReturn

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


variable {I J : X → Prop} {H F : (X → X → Prop) → X → Prop}

/-- Put one unit at an occupied index and zero elsewhere. No equality
    decision on the index carrier is used. -/
theorem zonal_spike (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (hi : I i) :
    H (fun j x => (i = j ∧ x = e) ∨ (i ≠ j ∧ x = o)) e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) e
  refine sum (fun S G => IndexSum Q o S G ∧
    (S i → G (fun j x => (i = j ∧ x = e) ∨ (i ≠ j ∧ x = o)) e))
    ⟨index_empty,fun no => no.elim⟩ ?_ |>.2 <| hi
  intro S G k ih fresh
  refine ⟨index_next ih.1 fresh,?_⟩
  intro mem
  rcases mem with old|eq
  · exact ⟨e,o,ih.2 old,.inr ⟨fun eq => fresh (eq ▸ old),rfl⟩,zero.2⟩
  subst k
  refine ⟨o,e,?_,.inl ⟨rfl,rfl⟩,zero.1⟩
  exact index_map ih.1 (index_zero w ih.1)
    (fun j _ hj eq => .inr ⟨fun ij => fresh (ij.symm ▸ hj),eq⟩)

/-- Exchange the two sums of the identity matrix. Hence any two
    enumerations of the same indices give the same unit count. -/
theorem zonal_count_same (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : IndexSum Q o I H) (right : IndexSum Q o J F) (same : ∀ i, I i ↔ J i)
    (ha : H (fun _ x => x = e) a) (hb : F (fun _ x => x = e) b) :
    SameRow Q a b := by
  let U := fun i j x : X => (i = j ∧ x = e) ∨ (i ≠ j ∧ x = o)
  have rows : H (fun i => F (U i)) a := by
    refine index_map left ha ?_
    intro i x hi eq
    subst x
    exact zonal_spike w right ((same i).mp hi)
  have cols := index_exchange_forward (U:=U) w pin left right rows
  have other : F (fun j => H (fun i => U i j)) b := by
    refine index_map right hb ?_
    intro j x hj eq
    subst x
    refine index_map left (zonal_spike w left ((same j).mpr hj)) ?_
    intro i v _ cell
    rcases cell with yes|no
    · exact .inl ⟨yes.1.symm,yes.2⟩
    exact .inr ⟨fun eq => no.1 eq.symm,no.2⟩
  refine index_single w right ?_ cols other
  intro j _ _ _ first second
  refine index_single w left ?_ first second
  intro i x y _ ax ay
  rcases ax with yes|no
  · have eq := (ay.resolve_right (fun ne => ne.1 yes.1)).2
    have xy := yes.2.trans eq.symm
    cases xy
    exact am_refl
  have eq := (ay.resolve_left (fun pos => no.1 pos.1)).2
  have xy := no.2.trans eq.symm
  cases xy
  exact am_refl

theorem zonal_segment_size (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (seg : BandSegment Q e o n m I H) :
    IntrinsicSum Q n e m := by
  obtain ⟨k,nk⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨J,F,std⟩ := band_segment w pin hn nk
  have km := zonal_count_same w pin std.1 seg.1
    (fun i => (std.2.1 i).trans (seg.2.1 i).symm) std.2.2 seg.2.2
  exact (ag_rows w am_refl am_refl km).mp nk

#print axioms zonal_spike
#print axioms zonal_count_same
#print axioms zonal_segment_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
