import NativeSignedMeasuresDual

/-! The two orders of a pair of motions admit a common slide. One image tests incidence, the other returns to the origin under a unit slide. -/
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


variable {T : X → X → Prop}

def ReturnsTo (Q : X → X → Prop) (e f o : X) :=
  ∀ M N, Generation.Parallel Q M → Generation.Parallel Q N → M o o → N o o →
    ∃ T S u v r s, Slide Q f T ∧ Slide Q f S ∧
      Chain M N e u ∧ Chain N M e v ∧ T u r ∧ T v s ∧ Q r e ∧ S o e ∧ S s o

def ReturnsAlong (Q : X → X → Prop) (e f o : X) :=
  ∀ M N T S u v r s, Generation.Parallel Q M → Generation.Parallel Q N → M o o → N o o →
    Slide Q f T → Slide Q f S → S o e → Chain M N e u → Chain N M e v →
    T u r → T v s → (Q r e ↔ S s o)

variable (p : Spine Q e f o)
include p

theorem slide_target (rx : Radial Q e x) (ry : Radial Q e y) :
    ∃ T, Slide Q f T ∧ T x y := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,h⟩ := ops.solve p.origin rx ry
  obtain ⟨_,_,_,m,_,v⟩ := (shift_iff p).mpr (ops.commute p.origin h)
  exact ⟨_,m,v⟩

theorem slide_radial (m : Slide Q f T) (rx : Radial Q e x) (t : T x y) :
    Radial Q e y :=
  (p.low y).mpr (link ((p.low x).mp rx) (m.along t))

theorem slide_read (m : Slide Q f S) (se : S o e) (rx : Radial Q e x) (sx : S x o) :
    Plus Q e f e x o :=
  shift_sum p ⟨.inl rfl,rx,S,m,se,sx⟩

theorem slide_unique (m : Slide Q f T) (rx : Radial Q e x) (l : T x y) (r : T x z) :
    y=z :=
  p.axis_unique (slide_radial p m rx l) (slide_radial p m rx r)
    ((m.compare p.unit l r).mp ident)

/-- The identity pair already forces normalization. -/
theorem ReturnsTo.anchor (h : ReturnsTo Q e f o) : Anchor Q e := by
  have idp : Generation.Parallel Q Eq := by
    refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
    rintro _ _ _ _ _ _ rfl rfl
    exact Iff.rfl
  obtain ⟨T,S,u,v,r,s,t,m,⟨_,ea,au⟩,⟨_,eb,bv⟩,tr,ts,hit,se,so⟩ := h Eq Eq idp idp rfl rfl
  have et : T e r := (Eq.trans ea au).symm ▸ tr
  have st : T e s := (Eq.trans eb bv).symm ▸ ts
  have rs := slide_radial p t (.inl rfl) st
  have neg := (Seed.moves p.incidence p.moves).commute p.origin (slide_read p m se rs so)
  exact ⟨o,s,p.origin,rs,((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.2.2,
    slide_unique p t (.inl rfl) et st ▸ hit⟩

theorem ReturnsTo.meeting (h : ReturnsTo Q e f o) : MeetCommute Q := by
  intro a ha M N m n mo no
  have ao := p.pin ha
  subst a
  obtain ⟨T,S,u,v,r,s,t,j,mu,nv,tr,ts,hit,se,so⟩ := h M N m n mo no
  have ru := p.parallel_axis (chain_parallel m n) ⟨_,mo,no⟩ (.inl rfl) mu
  have rv := p.parallel_axis (chain_parallel n m) ⟨_,no,mo⟩ (.inl rfl) nv
  have rr := slide_radial p t ru tr
  have rs := slide_radial p t rv ts
  have edge := (anchor_edge p.incidence p.moves (h.anchor p) rs).mpr
    ⟨o,p.origin,slide_read p j se rs so⟩
  have eq := ((p.pencil rr (fun z => z e hit) s).mpr rs).resolve_right
    (fun g => g ⟨e,hit,p.symmetric edge⟩)
  subst s
  have uv := p.axis_unique ru rv ((t.compare p.unit tr ts).mpr ident)
  subst v
  exact ⟨e,u,u,p.unit,mu,nv,fun _ => Iff.rfl⟩

theorem ReturnsTo.start (h : ReturnsTo Q e f o) : Start Q e f o := by
  obtain ⟨_,_,z,_,w,g⟩ := h.anchor p
  exact ⟨weak_sketch_iff.mpr p,(meet_commute_iff p).mp (h.meeting p),
    (contact_iff p).mpr ⟨_,_,z,w,g⟩⟩

theorem slide_hit (a : Anchor Q e) (m : Slide Q f S) (se : S o e)
    (rx : Radial Q e x) : Q x e ↔ S x o := by
  constructor
  · intro hit
    obtain ⟨b,hb,w⟩ := (anchor_edge p.incidence p.moves a rx).mp (p.symmetric hit)
    obtain ⟨u,su⟩ := m.total x
    have sum := shift_sum p ⟨.inl rfl,rx,S,m,se,su⟩
    exact p.incidence.single p.moves sum (p.pin hb ▸ w) ▸ su
  · intro so
    exact p.symmetric ((anchor_edge p.incidence p.moves a rx).mpr
      ⟨o,p.origin,slide_read p m se rx so⟩)

theorem slide_along (h : Start Q e f o) : ReturnsAlong Q e f o := by
  rintro M N T S u v r s m n mo no t j se ⟨a,ma,nu⟩ ⟨b,nb,mv⟩ tr ts
  have eq := (commute_iff p).mp h.2.1 M N m n mo no a b v u ma nb mv nu
  subst v
  have ru := p.parallel_axis n no (p.parallel_axis m mo (.inl rfl) ma) nu
  obtain rfl := slide_unique p t ru tr ts
  exact slide_hit p (axial_normal p (.inl rfl) ((contact_iff p).mp h.2.2)) j se
    (slide_radial p t ru tr)

theorem ReturnsAlong.returns (h : ReturnsAlong Q e f o) : ReturnsTo Q e f o := by
  intro M N m n mo no
  obtain ⟨u,mu⟩ := (chain_parallel m n).total e
  obtain ⟨v,nv⟩ := (chain_parallel n m).total e
  obtain ⟨S,j,se⟩ := p.axis_slide (.inl rfl)
  obtain ⟨s,so⟩ := j.onto o
  have rs := (p.low s).mpr (flip (j.along so))
  have rv := p.parallel_axis (chain_parallel n m) ⟨_,no,mo⟩ (.inl rfl) nv
  obtain ⟨T,t,ts⟩ := slide_target p rv rs
  obtain ⟨r,tr⟩ := t.total u
  exact ⟨T,S,u,v,r,s,t,j,mu,nv,tr,ts,
    (h M N T S u v r s m n mo no t j se mu nv tr ts).mpr so,se,so⟩

theorem slide_return_iff : ReturnsTo Q e f o ↔ Start Q e f o :=
  ⟨ReturnsTo.start p,fun h => (slide_along p h).returns p⟩

theorem slide_along_iff : ReturnsAlong Q e f o ↔ Start Q e f o :=
  ⟨fun h => (h.returns p).start p,slide_along p⟩

#print axioms ReturnsTo
#print axioms ReturnsAlong
#print axioms slide_target
#print axioms slide_radial
#print axioms slide_read
#print axioms slide_unique
#print axioms ReturnsTo.anchor
#print axioms ReturnsTo.meeting
#print axioms ReturnsTo.start
#print axioms slide_hit
#print axioms slide_along
#print axioms ReturnsAlong.returns
#print axioms slide_return_iff
#print axioms slide_along_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
