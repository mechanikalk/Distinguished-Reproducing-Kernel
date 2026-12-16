import NativeStateSymmetryBase

/-! Transport the incidence spine along a correspondence. Distinguishing representatives on the new axis and excluding distinguishable copies of a row are the exact conditions on the target. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def DistinctAxis (Q : X → X → Prop) (e : X) :=
  ∀ {x y}, Radial Q e x → SameRow Q y x → y=x

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {g' i' t' a' b' : Y}

def Across (G : X → Y → Prop) (S : X → X → Prop) (u v : Y) :=
  ∃ x y, G x u ∧ S x y ∧ G y v

section
variable (d : Bridge Q R G)
include d

theorem across_projections (source : ∀ x, ∃ y, M x y) (target : ∀ y, ∃ x, M x y) :
    (∀ u, ∃ v, Across G M u v) ∧ (∀ v, ∃ u, Across G M u v) := by
  constructor
  · intro u
    obtain ⟨x,xu⟩ := d.right u
    obtain ⟨y,xy⟩ := source x
    obtain ⟨v,yv⟩ := d.left y
    exact ⟨v,x,y,xu,xy,yv⟩
  · intro v
    obtain ⟨y,yv⟩ := d.right v
    obtain ⟨x,xy⟩ := target y
    obtain ⟨u,xu⟩ := d.left x
    exact ⟨u,x,y,xu,xy,yv⟩

theorem across_bridge (h : Bridge Q Q S) : Bridge R R (Across G S) := by
  obtain ⟨l,r⟩ := across_projections d h.left h.right
  refine ⟨l,r,?_⟩
  rintro _ _ _ _ ⟨_,_,a,b,c⟩ ⟨_,_,u,v,w⟩
  exact (d.edge a u).symm.trans ((h.edge b v).trans (d.edge c w))

theorem across_parallel (h : Generation.Parallel Q M) : Generation.Parallel R (Across G M) := by
  obtain ⟨l,r⟩ := across_projections d h.total h.onto
  refine ⟨l,r,?_⟩
  rintro j _ _ _ _ nj ⟨_,_,a,b,c⟩ ⟨_,_,u,v,w⟩
  obtain ⟨k,kj⟩ := d.right j
  have eq := h.compare (fun z => nj ((d.origin kj).mp z)) b v
  exact ⟨fun s => d.same kj c w (eq.mp (d.flip.same kj a u s)),
    fun s => d.same kj a u (eq.mpr (d.flip.same kj c w s))⟩

theorem across_slide (n : G f i') (h : Slide Q f M) : Slide R i' (Across G M) := by
  refine ⟨across_parallel d h.toParallel,?_⟩
  rintro _ _ ⟨_,_,a,b,c⟩
  exact d.same n a c (h.along b)

theorem across_exchange (m : G e g') (n : G f i') (h : ExchangeAxes Q e f) :
    ExchangeAxes R g' i' := by
  obtain ⟨S,c,ef,fe,fix⟩ := h
  refine ⟨_,across_bridge d c,⟨_,_,m,ef,n⟩,⟨_,_,n,fe,m⟩,?_⟩
  intro k x ck rx
  obtain ⟨l,lk⟩ := d.right k
  obtain ⟨_,u,_,ru⟩ := d.flip.ray lk rx
  exact ⟨_,_,u,fix (d.flip.corner m n lk ck) ru,u⟩

theorem across_homogeneous (m : G e g') (thin : Thin R) (h : Homogeneous Q e) :
    Homogeneous R g' := by
  intro u
  obtain ⟨x,xu⟩ := d.right u
  obtain ⟨S,y,j,xy,ry⟩ := h.transitive x
  obtain ⟨v,yv,_,rv⟩ := d.ray m ry
  have uv : Across G S u v := ⟨x,y,xu,xy,yv⟩
  exact ⟨_,_,across_bridge d j,uv,rv,fun _ t => thin ((across_bridge d j).flip.same_row uv t)⟩

end

section
variable (p : Spine Q e f o) (d : Bridge Q R G) (m : G e g')
include p d m

theorem across_pencil (a : DistinctAxis R g') (ra : Radial R g' a')
    (na : ¬ Origin R a') (v : Y) : Radial R a' v ↔ Radial R g' v := by
  obtain ⟨x,xu,_,rx⟩ := d.flip.ray m ra
  have axis := p.pencil rx (fun h => na ((d.origin xu).mp h))
  constructor
  · intro rv
    obtain ⟨_,yv,_,ry⟩ := d.flip.ray xu rv
    obtain ⟨_,yw,_,rw⟩ := d.ray m ((axis _).mp ry)
    exact (a rw (d.same_row yv yw)).symm ▸ rw
  · intro rv
    obtain ⟨_,yv,_,ry⟩ := d.flip.ray m rv
    obtain ⟨_,yw,_,rw⟩ := d.ray xu ((axis _).mpr ry)
    exact a rv (d.same_row yw yv) ▸ rw

theorem across_transport (n : G f i') (w : G o t') (a : DistinctAxis R g')
    (thin : Thin R) : Spine R g' i' t' := by
  have ht := (d.origin w).mp p.origin
  refine ⟨ht,?_,fun h => p.unit ((d.origin m).mpr h),?_,across_pencil p d m a,?_,
    across_exchange d m n p.exchange,across_homogeneous d m thin p.orbits,?_,?_⟩
  · intro v hv
    exact a (zero_axis ht) fun y => ⟨fun k => (hv y k).elim,fun k => (ht y k).elim⟩
  · intro v
    constructor
    · intro rv
      obtain ⟨_,yv,_,ry⟩ := d.flip.ray m rv
      exact d.same n w yv ((p.low _).mp ry)
    · intro hv
      obtain ⟨_,yv⟩ := d.right v
      obtain ⟨_,yu,_,ru⟩ := d.ray m ((p.low _).mpr (d.flip.same n w yv hv))
      exact (a ru (d.same_row yv yu)).symm ▸ ru
  · intro u v ru hit
    obtain ⟨_,xu,_,rx⟩ := d.flip.ray m ru
    obtain ⟨_,yv⟩ := d.right v
    exact (d.edge yv xu).mp (p.reverse rx ((d.edge xu yv).mpr hit))
  · intro u
    obtain ⟨x,xu⟩ := d.right u
    obtain ⟨_,y,j,xy,sy⟩ := p.center x
    obtain ⟨v,yv⟩ := d.left y
    exact ⟨_,v,across_slide d n j,⟨_,_,xu,xy,yv⟩,d.same m w yv sy⟩
  · intro u ru nu
    obtain ⟨_,xu,_,rx⟩ := d.flip.ray m ru
    obtain ⟨_,j,mo,mx⟩ := p.normalize rx (fun h => nu ((d.origin xu).mp h))
    exact ⟨_,t',across_parallel d j,ht,⟨_,_,w,mo,w⟩,_,_,m,mx,xu⟩

theorem across_criterion (n : G f i') (w : G o t') :
    Spine R g' i' t' ↔ DistinctAxis R g' ∧ Thin R :=
  ⟨fun h => ⟨fun r => h.axis r,h.thin⟩,fun h => across_transport p d m n w h.1 h.2⟩

end

theorem across_spine (p : Spine Q e f o) (d : Bridge Q Q D) (m : D e g) (n : D f i)
    (a : DistinctAxis Q g) : Spine Q g i o :=
  across_transport p d m n (p.bridge_pin d) a p.thin

theorem across_iff (p : Spine Q e f o) (d : Bridge Q Q D) (m : D e g) (n : D f i) :
    Spine Q g i o ↔ DistinctAxis Q g :=
  ⟨fun h => fun {x y} r => h.axis r,across_spine p d m n⟩

#print axioms DistinctAxis
#print axioms Across
#print axioms across_projections
#print axioms across_bridge
#print axioms across_parallel
#print axioms across_slide
#print axioms across_exchange
#print axioms across_homogeneous
#print axioms across_pencil
#print axioms across_transport
#print axioms across_criterion
#print axioms across_spine
#print axioms across_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
