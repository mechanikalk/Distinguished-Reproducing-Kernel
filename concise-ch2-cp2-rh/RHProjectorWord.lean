import RHDyadProjector
import RHProjectorAction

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


variable {ι : Type} {α β γ : ι} {Y : ι → X × X}
variable {H : (ι → ι → X → Prop) → X → Prop}

theorem dyad_step (w : rw_marked Q e o f M D P) (dy : Dyad Q e o sign A C R)
    (move : Projector Q e o sign B C U) :
    Dyad Q e o sign A U (Chain R (Projector Q e o sign B)) := by
  have save := move
  obtain ⟨_,_,_,bb,nd,_,_,iu⟩ := save
  refine ⟨dy.1,am_closed w iu.1 (hs_args w bb).1,?_,?_⟩
  · intro F r
    obtain ⟨V,h⟩ := dy.2.2.1 F r
    obtain ⟨W,v⟩ := projector_total (A:=V) w bb nd (dyad_output w dy h)
    exact ⟨W,V,h,v⟩
  rintro F W ⟨V,h,v⟩
  obtain ⟨a,fa,ac⟩ := dy.2.2.2 _ _ h
  obtain ⟨Z,au⟩ := carrier_scale w (hs_axis w fa) U
  obtain ⟨eq,eq'⟩ := projector_single w (projector_smul w move ac au) v
  exact ⟨a,fa,am_move w au.1 am_refl am_refl eq,am_move w au.2 am_refl am_refl eq'⟩

/-- An edge i → j contributes the projection onto its source, applied
    after all the earlier projections. The two endpoints, word and
    operator graph are generated together, without any trace constraint. -/
def ProjectionProduct (Q : X → X → Prop) (e o : X) (sign : Bool) {ι : Type}
    (Y : ι → X × X) (α β : ι) (H : (ι → ι → X → Prop) → X → Prop)
    (R : (X × X) → (X × X) → Prop) :=
  ∀ S : ι → ι → ((ι → ι → X → Prop) → X → Prop) →
      ((X × X) → (X × X) → Prop) → Prop,
    (∀ i j, S i j (fun U => U i j) (Projector Q e o sign (Y i))) →
    (∀ i j k h T, S i j h T →
      S i k (SnocEdge Q e o h j k) (Chain T (Projector Q e o sign (Y j)))) →
    S α β H R

theorem projection_edge :
    ProjectionProduct Q e o sign Y α β (fun U => U α β) (Projector Q e o sign (Y α)) :=
  fun _ start _ => start α β

theorem projection_snoc (h : ProjectionProduct Q e o sign Y α β H R) :
    ProjectionProduct Q e o sign Y α γ (SnocEdge Q e o H β γ)
      (Chain R (Projector Q e o sign (Y β))) :=
  fun S start step => step α β γ H R (h S start step)

theorem projection_word (h : ProjectionProduct Q e o sign Y α β H R) :
    EdgeWord Q e o α β H :=
  h (fun i j g _ => EdgeWord Q e o i j g) (fun _ _ => word_edge)
    (fun _ _ _ _ _ p => word_snoc p)

theorem word_projection (path : EdgeWord Q e o α β H) (sign : Bool) (Y : ι → X × X) :
    ∃ R, ProjectionProduct Q e o sign Y α β H R := by
  refine path (fun i j g => ∃ R, ProjectionProduct Q e o sign Y i j g R)
    (fun _ _ => ⟨_,projection_edge⟩) ?_
  rintro i j k g ⟨_,p⟩
  exact ⟨_,projection_snoc p⟩

/-- The open product has rank at most one. Testing its image vector
    against the last vertex evaluates precisely the normalized word. -/
theorem projection_dyad (w : rw_marked Q e o f M D P)
    (ra : ∀ i, Aligned Q e (Y i).1)
    (na : ∀ i, ¬ hs_form Q e o sign (Y i) (Y i) o)
    (path : ProjectionProduct Q e o sign Y α β H R) :
    ∃ C, Dyad Q e o sign (Y α) C R ∧ ∀ t, hs_form Q e o sign C (Y β) t ↔
      H (fun i j => OutgoingRatio Q e o (hs_form Q e o sign) (Y i) (Y j)) t := by
  have pole (i : ι) : ∃ d, hs_form Q e o sign (Y i) (Y i) d ∧ ¬ SameRow Q d o := by
    obtain ⟨d,h⟩ := hs_total w sign (ra i) (ra i) (Y i).2 (Y i).2
    exact ⟨d,h,fun z => na i ((hs_zero w h).mp z)⟩
  refine path (fun i j g T => ∃ C, Dyad Q e o sign (Y i) C T ∧ ∀ t,
    hs_form Q e o sign C (Y j) t ↔
      g (fun i j => OutgoingRatio Q e o (hs_form Q e o sign) (Y i) (Y j)) t) ?_ ?_
  · intro i j
    obtain ⟨_,ii,nd⟩ := pole i
    obtain ⟨C,dy,read⟩ := projector_dyad w ii nd
    exact ⟨C,dy,read (Y j)⟩
  rintro i j k g T ⟨C,dy,read⟩
  obtain ⟨_,jj,nd⟩ := pole j
  obtain ⟨U,move⟩ := projector_total (A:=C) w jj nd dy.2.1
  refine ⟨U,dyad_step w dy move,?_⟩
  intro t
  constructor
  · intro uk
    obtain ⟨a,cj⟩ := hs_total w sign dy.2.1 (ra j) C.2 (Y j).2
    obtain ⟨b,jk⟩ := gram_ratio_total (A:=Y j) (B:=Y k) w sign (ra j) (ra k) (na j)
    obtain ⟨s,ab,_⟩ := am_total w (hs_axis w cj) b
    have eq := hs_unique w (projector_contract w move cj jk ab) uk
    exact ⟨a,b,(read a).mp cj,jk,am_move w ab am_refl am_refl eq⟩
  rintro ⟨a,b,h,jk,ab⟩
  exact projector_contract w move ((read a).mpr h) jk ab

theorem projection_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ra : ∀ i, Aligned Q e (Y i).1)
    (na : ∀ i, ¬ hs_form Q e o sign (Y i) (Y i) o)
    (path : ProjectionProduct Q e o sign Y α α H R) :
    CarrierTrace Q e o f R t ↔
      H (fun i j => OutgoingRatio Q e o (hs_form Q e o sign) (Y i) (Y j)) t := by
  obtain ⟨_,dy,read⟩ := projection_dyad w ra na path
  exact (dyad_trace w pin dy).trans (read t)

#print axioms dyad_step
#print axioms ProjectionProduct
#print axioms projection_edge
#print axioms projection_snoc
#print axioms projection_word
#print axioms word_projection
#print axioms projection_dyad
#print axioms projection_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
