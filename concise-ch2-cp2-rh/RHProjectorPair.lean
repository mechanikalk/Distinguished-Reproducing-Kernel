import RHTraceDifference
import RHGramTriangle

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


theorem projector_out (w : rw_marked Q e o f M D P) (p : Projector Q e o sign Z A B) :
    Aligned Q e B.1 := by
  obtain ⟨_,_,_,zz,_,_,_,iz⟩ := p
  exact am_closed w iz.1 (hs_args w zz).1

theorem projector_axes (w : rw_marked Q e o f M D P)
    (zz : hs_form Q e o sign Z Z d) (nd : ¬ SameRow Q d o) :
    hs_defined Q e (Projector Q e o sign Z) :=
  fun _ => projector_total w zz nd

theorem dyad_seed (w : rw_marked Q e o f M D P)
    (h : OutgoingRatio Q e o (hs_form Q e o sign) A B x) :
    ∃ C, Dyad Q e o sign A C (Projector Q e o sign A) ∧ hs_form Q e o sign C B x := by
  have save := h
  obtain ⟨_,_,aa,_,nd,_⟩ := save
  obtain ⟨C,dy,read⟩ := projector_dyad w aa nd
  exact ⟨C,dy,(read B x).mpr h⟩

theorem dyad_next (w : rw_marked Q e o f M D P)
    (h : ∃ C, Dyad Q e o sign A C R ∧ hs_form Q e o sign C B x)
    (edge : OutgoingRatio Q e o (hs_form Q e o sign) B Z y)
    (xy : am_mul Q e o x y t) :
    ∃ V, Dyad Q e o sign A V (Chain R (Projector Q e o sign B)) ∧
      hs_form Q e o sign V Z t := by
  obtain ⟨C,dy,cb⟩ := h
  have save := edge
  obtain ⟨_,_,bb,_,nd,_⟩ := save
  obtain ⟨V,p⟩ := projector_total (A:=C) w bb nd dy.2.1
  exact ⟨V,dyad_step w dy p,projector_contract w p cb edge xy⟩

theorem dyad_close (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : ∃ C, Dyad Q e o sign A C R ∧ hs_form Q e o sign C A x) :
    CarrierTrace Q e o f R t ↔ t = x := by
  obtain ⟨C,dy,ca⟩ := h
  refine (dyad_trace w pin dy).trans ⟨fun g =>
    pin (rw_exact pin (hs_axis w ca)) (hs_unique w g ca),?_⟩
  intro eq
  subst t
  exact ca

theorem projector_pair_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pair : GramCross Q e o sign A B B A a) :
    CarrierTrace Q e o f (Chain (Projector Q e o sign A) (Projector Q e o sign B)) t ↔
      t = a := by
  have save := pair
  obtain ⟨_,_,_,_,ab,ba,aa,bb,_,_,_,dc,nl,_⟩ := save
  have ra := (hs_args w aa).1
  have rb := (hs_args w bb).1
  obtain ⟨x,h⟩ := gram_ratio_total (A:=A) (B:=B) w sign ra rb
    (fun z => nl ((am_zero w dc).mpr (.inl (hs_unique w aa z))))
  obtain ⟨y,g⟩ := gram_ratio_total (A:=B) (B:=A) w sign rb ra
    (fun z => nl ((am_zero w dc).mpr (.inr (hs_unique w bb z))))
  exact dyad_close w pin (dyad_next w (dyad_seed w h) g (gram_pair_product w h g pair))

theorem projector_loop_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : GramLoop Q e o sign A B C r) :
    CarrierTrace Q e o f (Chain (Chain (Projector Q e o sign A) (Projector Q e o sign B))
      (Projector Q e o sign C)) t ↔ t = r := by
  obtain ⟨_,_,_,_,ab,bc,ca,xy,lz⟩ := h
  exact dyad_close w pin (dyad_next w (dyad_next w (dyad_seed w ab) bc xy) ca lz)

theorem projection_cycle (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {ι : Type} {Y : ι → X × X} {α : ι} {H : (ι → ι → X → Prop) → X → Prop}
    (ra : ∀ i, Aligned Q e (Y i).1) (na : ∀ i, ¬ hs_form Q e o sign (Y i) (Y i) o)
    (path : ProjectionProduct Q e o sign Y α α H R) :
    CycleProduct Q e o sign Y H t ↔ CarrierTrace Q e o f R t ∧ ¬ SameRow Q t o := by
  have read := projection_trace (t:=t) w pin ra na path
  have h := projection_word path
  have bridge : ∀ s, CycleProduct Q e o sign Y H s ↔
      H (fun i j => OutgoingRatio Q e o (hs_form Q e o sign) (Y i) (Y j)) s ∧
        ¬ SameRow Q s o := by
    refine h (fun _ _ G => ∀ s, CycleProduct Q e o sign Y G s ↔
      G (fun i j => OutgoingRatio Q e o (hs_form Q e o sign) (Y i) (Y j)) s ∧
        ¬ SameRow Q s o) ?_ ?_
    · intro i j a
      constructor
      · intro v
        have live := (cycle_edge_live w v).2
        obtain ⟨d,b,ii,ij,nd,_,ad⟩ := v
        exact ⟨⟨d,b,ii,ij,nd,ad⟩,live⟩
      rintro ⟨v,n⟩
      exact (gram_ratio_cycle w v).mpr n
    intro i j k G prev a
    constructor
    · rintro ⟨b,c,z,v,bc⟩
      obtain ⟨g,nb⟩ := (prev b).mp z
      have live := (cycle_edge_live w v).2
      obtain ⟨d,q,jj,jk,nd,_,cd⟩ := v
      exact ⟨⟨b,c,g,⟨d,q,jj,jk,nd,cd⟩,bc⟩,aq_live w bc nb live⟩
    rintro ⟨⟨b,c,z,v,bc⟩,n⟩
    exact ⟨b,c,(prev b).mpr ⟨z,fun u => n ((am_zero w bc).mpr (.inl u))⟩,
      (gram_ratio_cycle w v).mpr (fun u => n ((am_zero w bc).mpr (.inr u))),bc⟩
  exact (bridge t).trans ⟨fun h => ⟨read.mpr h.1,h.2⟩,fun h => ⟨read.mp h.1,h.2⟩⟩

#print axioms projector_out
#print axioms projector_axes
#print axioms dyad_seed
#print axioms dyad_next
#print axioms dyad_close
#print axioms projector_pair_trace
#print axioms projector_loop_trace
#print axioms projection_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
