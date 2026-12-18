import RHCenterAction
import RHGramRatios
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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

variable {ι : Type} {α β : ι}
variable {H : (ι → ι → X → Prop) → X → Prop}
variable {Y Y' : ι → X × X}

/-- The numerator can vanish. A change of representatives contributes
    precisely the two conjugated endpoint factors to an outgoing edge. -/
theorem outgoing_rescale (w : rw_marked Q e o f M D P)
    (ia : hs_smul Q e o i A U) (jb : hs_smul Q e o j B V)
    (ni : ¬ SameRow Q i o) (ip : am_star Q e o i p) (jq : am_star Q e o j q)
    (ab : OutgoingRatio Q e o (hs_form Q e o sign) A B b) :
    (∃ a, OutgoingRatio Q e o (hs_form Q e o sign) U V a ∧ Aligned Q e a) ∧
    ∀ a, OutgoingRatio Q e o (hs_form Q e o sign) U V a →
      ∃ s, am_mul Q e o p a s ∧ am_mul Q e o q b s := by
  obtain ⟨d,r,aa,h,nd,bd⟩ := ab
  obtain ⟨m,im,_⟩ := am_total w (ad_axis w ia.1) p
  obtain ⟨n,in',_⟩ := am_total w (ad_axis w ia.1) q
  obtain ⟨u,md,uu⟩ := gram_factor w aa ia ia ip im
  obtain ⟨v,nr,uv⟩ := gram_factor w h ia jb jq in'
  have nu := aq_live w md (aq_live w im ni (fun z => ni ((aq_star_zero w ip).mp z))) nd
  obtain ⟨a,au⟩ := ap_divide w (hs_axis w uu) (hs_axis w uv) nu
  exact ⟨⟨a,⟨u,v,uu,uv,nu,au⟩,ad_axis w au⟩,fun _ g =>
    outgoing_factor w ni nd (hs_axis w aa) (am_star_axis w (am_star_rev w ip))
      (am_star_axis w (am_star_rev w jq)) im in' md nr bd ((gram_ratio_at w uu uv).mp g).2⟩

theorem outgoing_descent (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α H)
    (change : ∀ n, ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (Y n) (Y' n))
    (h : H (fun i j => OutgoingRatio Q e o (hs_form Q e o sign) (Y i) (Y j)) x) :
    H (fun i j => OutgoingRatio Q e o (hs_form Q e o sign) (Y' i) (Y' j)) x := by
  let L := fun i j => OutgoingRatio Q e o (hs_form Q e o sign) (Y i) (Y j)
  let N := fun i j => OutgoingRatio Q e o (hs_form Q e o sign) (Y' i) (Y' j)
  let T := fun n p => ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (Y n) (Y' n) ∧ am_star Q e o l p
  have weights : ∀ n, ∃ p, T n p ∧ ¬ SameRow Q p o := by
    intro n
    obtain ⟨l,nl,ia⟩ := change n
    obtain ⟨p,_,lp,_⟩ := am_star_total w (ad_axis w ia.1)
    exact ⟨p,⟨l,nl,ia,lp⟩,fun z => nl ((aq_star_zero w lp).mp z)⟩
  have step : ∀ i j b, L i j b → ∃ a, N i j a ∧ Aligned Q e a := by
    intro i j b g
    obtain ⟨_,⟨_,ni,ia,ip⟩,_⟩ := weights i
    obtain ⟨_,⟨_,_,jb,jq⟩,_⟩ := weights j
    exact (outgoing_rescale w ia jb ni ip jq g).1
  obtain ⟨y,g,ry⟩ := word_lift w path step h
  have eq : x = y := by
    refine pin (rw_exact pin ry) (am_rev
      (closed_telescope (U:=N) (V:=L) w path weights ?_ g h))
    rintro i j a b ha hb p q ⟨_,ni,ia,ip⟩ ⟨_,_,jb,jq⟩
    exact (outgoing_rescale w ia jb ni ip jq hb).2 a ha
  cases eq
  exact g

/-- The graph of every normalized closed product is unchanged. Even
    diagonal liveness is only required on edges actually evaluated. -/
theorem outgoing_gauge (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α α H)
    (change : ∀ n, ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (Y n) (Y' n)) :
    H (fun i j => OutgoingRatio Q e o (hs_form Q e o sign) (Y i) (Y j)) x ↔
    H (fun i j => OutgoingRatio Q e o (hs_form Q e o sign) (Y' i) (Y' j)) x := by
  refine ⟨outgoing_descent w pin path change,outgoing_descent w pin path ?_⟩
  intro n
  obtain ⟨_,ni,ia⟩ := change n
  obtain ⟨j,ju,nj⟩ := projector_unscale w ia ni
  exact ⟨j,nj,ju⟩

/-- The operator graph already descends for an open word. This also
    gives trace descent without any mixed-entry condition. -/
theorem projection_product_gauge (w : rw_marked Q e o f M D P)
    (change : ∀ n, ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (Y n) (Y' n))
    (path : ProjectionProduct Q e o sign Y α β H R) :
    ∃ S, ProjectionProduct Q e o sign Y' α β H S ∧
      (∀ A B, R A B ↔ S A B) ∧ ∀ t, CarrierTrace Q e o f R t ↔ CarrierTrace Q e o f S t := by
  have graph : ∃ S, ProjectionProduct Q e o sign Y' α β H S ∧ ∀ A B, R A B ↔ S A B := by
    refine path (fun i j g T => ∃ S, ProjectionProduct Q e o sign Y' i j g S ∧
      ∀ A B, T A B ↔ S A B) ?_ ?_
    · intro i j
      obtain ⟨_,ni,ia⟩ := change i
      exact ⟨_,projection_edge,fun _ _ => projector_descent w ia ni⟩
    rintro i j k g T ⟨S,pp,agree⟩
    obtain ⟨_,nj,jb⟩ := change j
    refine ⟨_,projection_snoc pp,?_⟩
    intro A B
    constructor
    · rintro ⟨C,h,p⟩
      exact ⟨C,(agree _ _).mp h,(projector_descent w jb nj).mp p⟩
    rintro ⟨C,h,p⟩
    exact ⟨C,(agree _ _).mpr h,(projector_descent w jb nj).mpr p⟩
  obtain ⟨S,pp,agree⟩ := graph
  refine ⟨S,pp,agree,?_⟩
  intro t
  constructor
  · rintro ⟨U,V,W,b,c,l,hu,hv,hw,rest⟩
    exact ⟨U,V,W,b,c,l,(agree _ _).mp hu,(agree _ _).mp hv,(agree _ _).mp hw,rest⟩
  rintro ⟨U,V,W,b,c,l,hu,hv,hw,rest⟩
  exact ⟨U,V,W,b,c,l,(agree _ _).mpr hu,(agree _ _).mpr hv,(agree _ _).mpr hw,rest⟩

#print axioms outgoing_rescale
#print axioms outgoing_descent
#print axioms outgoing_gauge
#print axioms projection_product_gauge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
