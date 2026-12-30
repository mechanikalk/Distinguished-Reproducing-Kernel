import NativePencilOrbitFourSeparation

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

/-! ## NativePencilOrbitDiagonal -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open NativeIncidencePlane (Same Corner)
variable {X : Type} {Q : X → X → Prop}
variable {e f g k x z o a r s t u : X}
variable {h q : X}
variable {M : X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem Spine.diagonal (ck : Corner Q e f k) :
    ¬ Origin Q k ∧ Same Q k e f ∧ Generation.Separates Q f k := by
  obtain ⟨_,g,ef,_,fix⟩ := p.exchange
  have nk : ¬ Origin Q k := fun hz => p.live
    (link (fun t _ => ⟨fun h => (p.origin _ h).elim,fun h => (hz _ h).elim⟩) (flip ck.1))
  have off : ¬ Aligned Q f k :=
    fun r => p.live (link ((p.vertical _).mpr r) (flip ck.1))
  exact ⟨nk,fun t rt => g.edge ef (fix ck rt),p.separates p.upright nk off⟩

theorem Spine.slide_check (m : Slide Q f M) (oa : M o a) (ex : M e x) :
    Same Q e o a ↔ Same Q e e x := by
  obtain ⟨k,ck⟩ := p.corner
  obtain ⟨nk,diag,sep⟩ := p.diagonal ck
  obtain ⟨z,fz⟩ := m.total f
  have exchange := (m.compare nk ex fz).mp diag
  have step := (m.compare p.unit oa fz).mp p.high
  constructor
  · intro za
    have rows := p.separate (link (flip p.high) (link za step)) (m.along fz)
    have q := link diag (link (fun t _ => rows t) (flip exchange))
    exact fun t _ => sep (m.along ex) q t
  · intro u
    have rows := p.separate u (m.along ex)
    have q := link (flip diag) (link (fun t _ => rows t) exchange)
    exact link p.high (link (fun t _ => sep (m.along fz) q t) (flip step))

theorem Spine.split (ra : Radial Q e a) : Origin Q a ∨ ¬ Origin Q a := by
  obtain ⟨_,m,oa⟩ := p.axis_slide ra
  obtain ⟨x,ex⟩ := m.total e
  have rx := (p.low _).mpr (link ((p.low _).mp (.inl rfl)) (m.along ex))
  rcases rx with eq|apart
  · have s := (p.slide_check m oa ex).mpr (eq ▸ (ident : Same Q e e e))
    exact .inl ((p.silent ra s).symm ▸ p.origin)
  · right
    intro hz
    obtain rfl := p.pin hz
    have eq := (p.slide_check m oa ex).mp ident
    exact p.live fun t rt =>
      ⟨fun h => (p.origin t h).elim,fun h => (apart ⟨_,h,(eq _ rt).mp h⟩).elim⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## NativePencilOrbitFour -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
open Seed Direction Generation
open NativeIncidencePlane (Origin Same)
variable {X : Type} {Q : X → X → Prop} {e f o k : X}
variable (p : Spine Q e f o)
include p

theorem perpendicular_crossing (nk : ¬ Origin Q k) :
    ∃ l, ¬ Origin Q l ∧ Crossing Q k l ∧ Same Q l o k := by
  obtain ⟨_,a,d,ka,ra⟩ := p.orbits.transitive k
  have na := fun hz => nk ((d.origin ka).mpr hz)
  obtain ⟨l,lf⟩ := d.right f
  refine ⟨l,fun hz => p.upright ((d.origin lf).mp hz),?_,
    d.flip.same lf (p.bridge_pin d.flip) ka ((p.low _).mp ra)⟩
  intro x y
  obtain ⟨_,dx⟩ := d.left x
  obtain ⟨_,dy⟩ := d.left y
  obtain ⟨_,u,v⟩ := p.crossing _ _
  obtain ⟨z,dz⟩ := d.right _
  exact ⟨z,d.flip.same ka dx dz ((p.change ra na _ _).mpr u),d.flip.same lf dz dy v⟩

theorem four : Four Q := by
  obtain ⟨k,col,row⟩ := p.corner
  have le : ¬ Same Q e o k := fun h => p.live (link h (flip col))
  have lf : ¬ Same Q f o k := by
    obtain ⟨_,d,ef,_⟩ := p.exchange
    exact fun h => p.live (d.flip.same ef (p.bridge_pin d.flip) ef (link h (flip row)))
  have nk : ¬ Origin Q k := fun hz => le ((p.pin hz).symm ▸ (ident (k:=e) (x:=o)))
  obtain ⟨l,nl,cross,s⟩ := p.perpendicular_crossing nk
  exact ⟨e,f,k,l,p.unit,p.upright,nk,nl,p.crossing,cross,
    p.separates p.unit nk (fun h => lf ((p.low k).mp ((p.aligned_axis k).mp h))),
    p.separates p.unit nl (fun h => le ((p.aligned_probe p.unit nl h _ _).mpr s)),
    p.separates p.upright nk (fun h => le ((p.vertical k).mpr h)),
    p.separates p.upright nl (fun h => lf ((p.aligned_probe p.upright nl h _ _).mpr s))⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine

/-! ## NativePencilOrbitPin -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g k x y w o a b d r s t u v : X}
variable {h : X}
variable (p : Spine Q e f o)
include p

theorem Spine.axis_unique (rx : Radial Q e x) (ry : Radial Q e y) (s : Same Q e x y) : x=y := by
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    exact (p.silent ry s).symm
  apply ((p.pencil rx nx y).mpr ry).resolve_right
  intro no
  apply nx
  intro k hit
  obtain ⟨_,ru,u⟩ := p.read k
  have edge := p.reverse ru ((u _ rx).mpr (p.reverse rx hit))
  exact no ⟨_,edge,(s _ ru).mp edge⟩

theorem Spine.axis (ra : Radial Q e a) (s : SameRow Q x a) : x=a :=
  p.axis_unique ((p.aligned_axis x).mp ⟨_,ra,fun t => (s t).symm⟩) ra (fun t _ => s t)

theorem Spine.thin : Thin Q := by
  intro x y same
  obtain ⟨_,u,d,dx,r,back⟩ := p.orbits x
  obtain ⟨v,dy⟩ := d.left y
  apply back
  have rows : SameRow Q v u := by
    intro w
    obtain ⟨_,dw⟩ := d.right w
    exact (d.edge dy dw).symm.trans ((same _).symm.trans (d.edge dx dw))
  exact p.axis r rows ▸ dy

theorem Spine.detect (test : ∀ t, Radial Q e t ∨ Radial Q f t → ¬ Q x t) : Origin Q x := by
  have a : Same Q e o x := fun t rt =>
    ⟨fun h => (p.origin _ h).elim,fun h => (test t (.inl rt) h).elim⟩
  have b : Same Q f o x := fun t rt =>
    ⟨fun h => (p.origin _ h).elim,fun h => (test t (.inr rt) h).elim⟩
  exact fun t h => p.origin t ((p.separate a b t).mpr h)

theorem Spine.symmetric (hit : Q x y) : Q y x := by
  obtain ⟨_,_,g,dx,rx⟩ := p.orbits.transitive x
  obtain ⟨_,dy⟩ := g.left y
  exact (g.edge dy dx).mpr (p.reverse rx ((g.edge dx dy).mp hit))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## NativeCellBase -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
open NativeIncidencePlane (Radial)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f x y w o r t : X}

theorem radial_row_pin (p : Spine Q e f o) (rx : Radial Q e x) (r : SameRow Q x y) : x=y := by
  have low := (p.low x).mp rx
  have ry := (p.low y).mpr (fun w t => (low w t).trans (r w))
  exact p.axis_unique rx ry (fun w _ => r w)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial)
open AreaLaw

/-! ## NativePencilOrbitRay -/
section
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g k z w o a d r t : X}
variable {h : X}
variable {M : X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem Spine.perp (z : X) : ∃ k, ¬ Origin Q k ∧ Same Q k o z := by
  obtain ⟨_,_,d,dz,rz⟩ := p.orbits.transitive z
  obtain ⟨_,df⟩ := d.right f
  exact ⟨_,fun hz => p.upright ((d.origin df).mp hz),
    d.flip.same df (p.bridge_pin d.flip) dz ((p.low _).mp rz)⟩

theorem Spine.on_ray (nk : ¬ Origin Q k) (nz : ¬ Origin Q z) (a : Same Q k o z)
    (r : Radial Q z w) : Same Q k o w := by
  intro t rt
  refine ⟨fun h => (p.origin t h).elim,fun hit => ?_⟩
  have nw : ¬ Origin Q w := fun g => g t hit
  have wz := (p.aligned_probe nz nw ⟨_,r,fun _ => Iff.rfl⟩ o k).mp (p.reciprocal_probe nk nz a)
  exact (p.origin t ((p.reciprocal_probe nw nk wz t rt).mpr hit)).elim

theorem Spine.normalize (ra : Radial Q e a) (na : ¬ Origin Q a) :
    ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e a := by
  obtain ⟨_,_,m,hz,mo,ma⟩ := p.scale _ ra na
  exact ⟨_,m,p.pin hz ▸ mo,ma⟩

end

/-! ## NativePencilOrbitSection -/
section
open PencilMoves (zero_axis)
open NativeIncidencePlane (Same Corner)
variable {X : Type} {Q : X → X → Prop}
variable {e f g k x z w o a b r s t u v : X}
variable {n h : X}
variable (p : Spine Q e f o)
include p

theorem Spine.slice (nz : ¬ Same Q e o z) (rt : Radial Q e t) :
    ∃ u, Radial Q z u ∧ Same Q e t u := by
  rcases p.split rt with h|nt
  · obtain rfl := p.pin h
    exact ⟨_,zero_axis p.origin,ident⟩
  obtain ⟨a,ra,az⟩ := p.read z
  have na : ¬ Origin Q a := by
    intro h
    obtain rfl := p.pin h
    exact nz az
  obtain ⟨_,m,mo,ma⟩ := p.normalize ra na
  obtain ⟨_,n,no,nt'⟩ := p.normalize rt nt
  obtain ⟨x,mx⟩ := m.onto z
  obtain ⟨w,nw⟩ := n.total x
  have tw := (n.compare p.unit nt' nw).mp ((m.compare p.unit ma mx).mpr az)
  have nZ : ¬ Origin Q z := by
    intro h
    obtain rfl := p.pin h
    exact nz ident
  obtain ⟨_,nk,s⟩ := p.perp z
  obtain ⟨_,r,rows⟩ := p.common_silent nk nZ s
    ((n.compare nk no nw).mp ((m.compare nk mo mx).mpr s))
  exact ⟨_,r,link tw (fun t _ => (rows t).symm)⟩

theorem Spine.slice_unique (nz : ¬ Same Q e o z) (row : SameRow Q z x)
    (r : Radial Q z u) (s : Radial Q x v) (uv : Same Q e u v) : SameRow Q u v := by
  obtain ⟨k,nk,a⟩ := p.perp z
  have ne : ¬ Aligned Q k e := fun g => nz ((p.aligned_probe nk p.unit g _ _).mp a)
  have nZ : ¬ Origin Q z := by
    intro h
    obtain rfl := p.pin h
    exact nz ident
  have nX : ¬ Origin Q x := fun h => nZ fun t hit => h _ ((row t).mp hit)
  have b := link a (show Same Q k z x from fun t _ => row t)
  exact p.separates nk p.unit ne
    (link (flip (p.on_ray nk nZ a r)) (p.on_ray nk nX b s)) uv

theorem Spine.diag_point (rb : Radial Q e b) :
    ∃ k w, Corner Q e f k ∧ Radial Q k w ∧ Same Q e b w := by
  obtain ⟨_,ck⟩ := p.corner
  obtain ⟨_,r,s⟩ := p.slice (fun u => p.live (link u (flip ck.1))) rb
  exact ⟨_,_,ck,r,s⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativePolarReturnMotion -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g j x y z o a b s t v : X}
variable {S : X → X → Prop}
variable {M D : X → X → Prop}

def ImagePoint (Q : X → X → Prop) (e o x : X) :=
  x=o ∨ ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e x

def Quiet (Q : X → X → Prop) (f o x : X) :=
  ∀ t, Radial Q f t → ImagePoint Q f o t → ¬ Q x t

def Resolve (Q : X → X → Prop) (e f o : X) :=
  ∀ x, ∃ a, ImagePoint Q e o a ∧ Same Q e a x ∧
    ∀ b, Quiet Q f o b → Same Q e b x → b=a

def Rotation (Q : X → X → Prop) (e o : X) :=
  ∀ x, ∃ S y, Bridge Q Q S ∧ S x y ∧ ImagePoint Q e o y ∧ ∀ z, S z y → ¬ x≠z

structure MotionCore (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  reverse : ∀ {a x}, ImagePoint Q e o a → Q a x → Q x a
  exchange : ExchangeAxes Q e f
  orbits : Rotation Q e o
  read : Resolve Q e f o

structure MotionSketch (Q : X → X → Prop) (e f o : X) : Prop extends MotionCore Q e f o where
  slide : ∃ M, Slide Q f M ∧ M o e
  unit : ¬ Origin Q e

theorem image_self (Q : X → X → Prop) (e o : X) :
    ImagePoint Q e o e := .inr ⟨Eq,unchanged Q,rfl,rfl⟩

theorem image_under (d : Bridge Q P D) (de : D e g) (do' : D o j) (dx : D x y)
    (ix : ImagePoint Q e o x) (pin : ∀ z, Origin P z → z=j) (ho : Origin Q o) :
    ImagePoint P g j y := by
  rcases ix with rfl|⟨_,m,mo,me⟩
  · exact .inl (pin y ((d.origin dx).mp ho))
  exact .inr ⟨_,transport_parallel d m,⟨_,_,do',mo,do'⟩,⟨_,_,de,me,dx⟩⟩

variable (d : MotionCore Q e f o)
include d

theorem MotionCore.symm (x y : X) (hit : Q x y) : Q y x := by
  obtain ⟨_,_,g,dx,rx,_⟩ := d.orbits x
  obtain ⟨_,dy⟩ := g.left y
  exact (g.edge dy dx).mpr (d.reverse rx ((g.edge dx dy).mp hit))

theorem MotionCore.active (live : ∃ x y, Q x y) : ¬ Origin Q e := by
  intro ne
  obtain ⟨x,y,hit⟩ := live
  obtain ⟨_,_,g,gx,ix,_⟩ := d.orbits x
  obtain ⟨z,gy⟩ := g.left y
  have v := (g.edge gx gy).mp hit
  rcases ix with rfl|⟨_,m,mo,mx⟩
  · exact d.origin _ v
  have nz : ¬ Origin Q z := fun h => h _ (d.symm _ _ v)
  have s : Same Q z o e :=
    fun t _ => ⟨fun h => (d.origin _ h).elim,fun h => (ne _ h).elim⟩
  exact d.origin z (((m.compare nz mo mx).mp s z (.inl rfl)).mpr v)

omit d in
theorem MotionSketch.upright (d : MotionSketch Q e f o) : ¬ Origin Q f := by
  obtain ⟨_,g,h,_⟩ := d.exchange
  exact fun z => d.unit ((g.origin h).mpr z)

end

/-! ## NativeIntrinsicTestNormalize -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f i k x y z o a b r t u : X}
variable {q : X}
variable {M : X → X → Prop}

def SectionMotion (Q : X → X → Prop) (e o x : X) :=
  ∃ M y, Generation.Parallel Q M ∧ M o o ∧ M y x ∧ Same Q e e y ∧
    ∀ a b, M e a → M e b → a=b

def TwoSections (Q : X → X → Prop) (e f o : X) :=
  (∀ x, Same Q e o x ∨ SectionMotion Q e o x) ∧
  (∀ x, Same Q f o x → (Same Q e o x → x=o) ∧ (Same Q e e x → x=e)) ∧
    ∀ x y, Radial Q e x → Radial Q f y → ¬ Q x y

variable (ho : Origin Q o) (ne : ¬ Origin Q e) (nf : ¬ Origin Q f)
    (sec : TwoSections Q e f o)
include ne nf sec

theorem section_pin (x : X) :
    ∃ a, ImagePoint Q e o a ∧ Same Q e a x ∧ ∀ z, Same Q f o z → Same Q e z x → z=a := by
  rcases sec.1 x with same|⟨M,y,m,mo,my,ey,unique⟩
  · exact ⟨o,.inl rfl,same,fun z q zx => (sec.2.1 z q).1 (link same (flip zx))⟩
  obtain ⟨a,ma⟩ := m.total e
  have ax := (m.compare ne ma my).mp ey
  refine ⟨a,.inr ⟨_,m,mo,ma⟩,ax,?_⟩
  intro z q zx
  obtain ⟨u,mu⟩ := m.onto z
  have eq := (sec.2.1 _ ((m.compare nf mo mu).mpr q)).2
    ((m.compare ne ma mu).mpr (link ax (flip zx)))
  exact unique _ _ (eq ▸ mu) ma

include ho in
theorem section_resolve (ax : ExchangeAxes Q e f) : Resolve Q e f o := by
  have reach {x} (rx : Radial Q e x) : ImagePoint Q e o x := by
    obtain ⟨a,i,_,pin⟩ := section_pin ne nf sec x
    have low : Same Q f o x := fun t rt =>
      ⟨fun k => (ho _ k).elim,fun k => (sec.2.2 x t rx rt k).elim⟩
    exact (pin x low ident).symm ▸ i
  have one (x) (hx : Origin Q x) : x=o := by
    have empty (a : X) : Same Q a o x := fun t _ =>
      ⟨fun k => (ho _ k).elim,fun k => (hx _ k).elim⟩
    exact (sec.2.1 _ (empty f)).1 (empty e)
  obtain ⟨_,d,ef,_⟩ := ax
  obtain ⟨_,do'⟩ := d.left o
  have fix := one _ ((d.origin do').mp ho) ▸ do'
  intro x
  obtain ⟨a,i,r,pin⟩ := section_pin ne nf sec x
  refine ⟨a,i,r,fun z q => pin z ?_⟩
  intro t rt
  obtain ⟨_,b,_,u⟩ := d.flip.ray ef rt
  exact ⟨fun k => (ho _ k).elim,fun k => (q _ rt (image_under d ef fix b (reach u) one ho) k).elim⟩

end

/-! ## NativeIntrinsicTestSlice -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i k x y z w o a b r s t : X}
variable {q : X}
variable {S : X → X → Prop}
variable {D : X → X → Prop}

theorem slice_silence (ho : Origin Q o) (d : Bridge Q Q D)
    (dk : D k t) (dx : D x y) (zero : Same Q k o x) : Same Q t o y := by
  obtain ⟨a,da⟩ := d.left o
  have ha := (d.origin da).mp ho
  exact link (fun w _ => ⟨fun h => (ho w h).elim,fun h => (ha w h).elim⟩)
    (d.same dk da dx zero)

theorem slice_normalize (ho : Origin Q o) (d : Bridge Q Q D) (de : D e f)
    (ne : ¬ Origin Q e) (r : Resolve Q e f o) (thin : Thin Q)
    (s : ∀ y, Same Q e e y → ∃ S b, Bridge Q Q S ∧ S y b ∧ Same Q f o b) :
    Rotation Q e o := by
  have nf : ¬ Origin Q f := fun z => ne ((d.origin de).mpr z)
  have finish {y : X} (h : Same Q f o y) : ImagePoint Q e o y := by
    obtain ⟨_,i,_,only⟩ := r y
    have q : Quiet Q f o y := fun t rt _ k => ho t ((h t rt).mpr k)
    exact (only y q ident).symm ▸ i
  intro x
  obtain ⟨a,i,read,_⟩ := r x
  rcases i with rfl|⟨_,m,mo,ma⟩
  · obtain ⟨_,dx⟩ := d.left x
    exact ⟨_,_,d,dx,finish (slice_silence ho d de dx read),
      fun _ t => thin (d.flip.same_row dx t)⟩
  obtain ⟨y,my⟩ := m.onto x
  obtain ⟨_,_,g,gy,low⟩ := s y ((m.compare ne ma my).mpr read)
  obtain ⟨k,gk⟩ := g.right f
  obtain ⟨_,gx⟩ := g.left x
  have nk : ¬ Origin Q k := fun z => nf ((g.origin gk).mp z)
  have y0 := slice_silence ho g.flip gk gy low
  have x0 := (m.compare nk mo my).mp y0
  exact ⟨_,_,g,gx,finish (slice_silence ho g gk gx x0),
    fun _ t => thin (g.flip.same_row gx t)⟩

end

/-! ## NativePolarReturnOrbit -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i j k x o a b r s t u v : X}
variable {D : X → X → Prop}
variable (d : MotionSketch Q e f o)
include d

theorem MotionSketch.bottom (r : ImagePoint Q e o a) : Same Q f o a := by
  obtain ⟨_,j,u⟩ := d.slide
  rcases r with rfl|⟨_,m,mo,ma⟩
  · exact ident
  exact (m.compare d.upright mo ma).mp (j.along u)

theorem MotionSketch.silent (h : Same Q f o x) : Quiet Q f o x :=
  fun t r _ v => d.origin _ ((h t r).mpr v)

theorem MotionSketch.quiet (x : X) : ImagePoint Q e o x ↔ Quiet Q f o x := by
  refine ⟨fun r => d.silent (d.bottom r),fun h => ?_⟩
  obtain ⟨_,i,_,k⟩ := d.read x
  exact (k _ h ident).symm ▸ i

theorem MotionSketch.low (x : X) : ImagePoint Q e o x ↔ Same Q f o x :=
  ⟨d.bottom,fun s => (d.quiet x).mpr (d.silent s)⟩

theorem MotionSketch.unique (ia : ImagePoint Q e o a) (ib : ImagePoint Q e o b)
    (s : Same Q e a b) : a=b := by
  obtain ⟨_,_,_,k⟩ := d.read b
  exact (k a ((d.quiet a).mp ia) s).trans (k b ((d.quiet b).mp ib) ident).symm

theorem MotionSketch.pin (hx : Origin Q x) : x=o :=
  d.unique ((d.quiet x).mpr (fun _ _ _ => hx _)) (.inl rfl)
    (fun _ _ => ⟨fun t => (hx _ t).elim,fun t => (d.origin _ t).elim⟩)

theorem MotionSketch.pin_bridge (g : Bridge Q Q D) : D o o := by
  obtain ⟨_,t⟩ := g.left o
  exact d.pin ((g.origin t).mp d.origin) ▸ t

end

/-! ## NativePolarReturnOblique -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g j k x y z w o a b r s t u v l : X}
variable {n h : X}
variable {M N : X → X → Prop}
variable (d : MotionSketch Q e f o)
include d

theorem MotionSketch.align (nr : ¬ Origin Q r) (m : Slide Q r M) (my : M o y)
    (ny : ¬ Same Q e o y) (x : X) : ∃ N u, Slide Q r N ∧ N o u ∧ Same Q e u x := by
  obtain ⟨a,ia,s,_⟩ := d.read x
  rcases ia with rfl|⟨_,k,ko,ka⟩
  · exact ⟨Eq,_,⟨unchanged Q,by rintro _ _ rfl; exact ident⟩,rfl,s⟩
  obtain ⟨b,ib,t,_⟩ := d.read y
  rcases ib with rfl|⟨_,l,lo,lb⟩
  · exact (ny t).elim
  have w := chain_parallel (parallel_reverse l) k
  obtain ⟨u,g⟩ := w.total y
  have s' := (w.compare d.unit (x:=b) (u:=a) ⟨e,lb,ka⟩ g).mp t
  exact ⟨_,u,via_motion (parallel_reverse w) nr m,⟨o,y,⟨o,lo,ko⟩,my,g⟩,link (flip s') s⟩

theorem MotionSketch.cross (nr : ¬ Origin Q r) (m : Slide Q r M) (my : M o y)
    (ny : ¬ Same Q e o y) : Crossing Q e r := by
  intro x z
  obtain ⟨_,_,k,ka,ax⟩ := d.align nr m my ny x
  obtain ⟨_,_,l,lb,bz⟩ := d.align nr m my ny z
  obtain ⟨w,lz⟩ := l.onto z
  have v := (l.compare d.unit lb lz).mpr bz
  obtain ⟨_,kv⟩ := k.total w
  exact ⟨_,link (flip ax) ((k.compare d.unit ka kv).mp v),
    link (flip (k.along kv)) (l.along lz)⟩

variable (incl : ∀ {a x}, ImagePoint Q e o a → ¬ Origin Q a → ImagePoint Q e o x → Radial Q a x)
include incl

theorem MotionSketch.dual_silent (ny : ¬ Origin Q y) (hy : Same Q e o y)
    (hx : Same Q y o x) : ImagePoint Q e o x := by
  obtain ⟨_,g,ef,fe,_⟩ := d.exchange
  obtain ⟨_,gy⟩ := g.left y
  obtain ⟨_,gx⟩ := g.left x
  have oo := d.pin_bridge g
  have r := (d.low _).mpr (g.same ef oo gy hy)
  have n := fun h => ny ((g.origin gy).mpr h)
  apply (d.quiet _).mpr
  intro t _ it hit
  obtain ⟨_,gt⟩ := g.left t
  have u := image_under g fe oo gt it (fun _ h => d.pin h) d.origin
  exact d.origin _ ((g.same gy oo gx hx _ (incl r n u)).mpr ((g.edge gx gt).mp hit))

theorem MotionSketch.oblique (nx : ¬ ImagePoint Q e o x) :
    ∃ r, Crossing Q e r ∧ ∀ u v, Same Q r u v → (Q x u ↔ Q x v) := by
  obtain ⟨_,_,g,gx,rx,_⟩ := d.orbits x
  obtain ⟨r,gr⟩ := g.right e
  obtain ⟨y,gy⟩ := g.right f
  have nr : ¬ Origin Q r := fun h => d.unit ((g.origin gr).mp h)
  have ny : ¬ Origin Q y := fun h => d.upright ((g.origin gy).mp h)
  have go := d.pin_bridge g
  have sep : ¬ Same Q e o y :=
    fun sy => nx (d.dual_silent incl ny sy (g.flip.same gy go gx (d.bottom rx)))
  obtain ⟨_,j,ef,fe,_⟩ := d.exchange
  obtain ⟨_,m,u⟩ := d.slide
  have t := via_slide g gr (via_slide j ef m)
  refine ⟨r,d.cross nr t ⟨o,f,go,⟨o,e,d.pin_bridge j,u,fe⟩,gy⟩ sep,?_⟩
  intro u v same
  obtain ⟨_,gu⟩ := g.left u
  obtain ⟨_,gv⟩ := g.left v
  have eq := g.same gr gu gv same _ (incl (image_self Q e o) d.unit rx)
  exact ⟨fun h => d.symm _ _ ((g.edge gv gx).mpr (eq.mp ((g.edge gu gx).mp (d.symm _ _ h)))),
    fun h => d.symm _ _ ((g.edge gu gx).mpr (eq.mpr ((g.edge gv gx).mp (d.symm _ _ h))))⟩

end

/-! ## NativePolarReturnPencilBase -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open PencilMoves (zero_axis)
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g j k x y z o a r s t u v : X}
variable {h : X}
variable {M : X → X → Prop}

structure PencilSketch (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  unit : ¬ Origin Q e
  reverse : ∀ {a x}, Radial Q e a → Q a x → Q x a
  axis : DistinctAxis Q e
  detect : Detects Q e f
  exchange : ExchangeAxes Q e f
  orbits : Homogeneous Q e
  slide : ∃ M, Slide Q f M ∧ M o e
  read : ∀ x, ∃ a, Radial Q e a ∧ Same Q e a x
  move : ∀ a, Radial Q e a → ¬ Origin Q a → ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e a

variable (d : PencilSketch Q e f o)
include d

theorem PencilSketch.upright : ¬ Origin Q f := by
  obtain ⟨_,g,h,_⟩ := d.exchange
  exact fun z => d.unit ((g.origin h).mpr z)

theorem PencilSketch.symm (x y : X) (hit : Q x y) : Q y x := by
  obtain ⟨_,_,g,dx,rx⟩ := d.orbits.transitive x
  obtain ⟨_,dy⟩ := g.left y
  exact (g.edge dy dx).mpr (d.reverse rx ((g.edge dx dy).mp hit))

theorem PencilSketch.pin (hx : Origin Q x) : x=o :=
  d.axis (zero_axis d.origin) fun _ =>
    ⟨fun g => (hx _ g).elim,fun g => (d.origin _ g).elim⟩

theorem PencilSketch.bottom (ra : Radial Q e a) : Same Q f o a := by
  intro t rt
  refine ⟨fun g => (d.origin _ g).elim,fun g => ?_⟩
  obtain ⟨_,m,mo,ma⟩ := d.move a ra (fun z => z t g)
  obtain ⟨_,j,u⟩ := d.slide
  exact ((m.compare d.upright mo ma).mp (j.along u) t rt).mpr g

theorem PencilSketch.identify (ra : Radial Q e a) (s : Same Q e a x) (h : Same Q f o x) : x=a := by
  have rows (na : ¬ Origin Q a) : SameRow Q a x := by
    obtain ⟨_,m,mo,ma⟩ := d.move a ra na
    obtain ⟨_,j,u⟩ := d.slide
    exact detects_row d.detect d.symm d.origin d.unit d.upright
      (parallel_join j.toParallel (parallel_reverse m)) ⟨e,u,ma⟩ s (link (flip (d.bottom ra)) h)
  apply d.axis ra
  intro t
  constructor
  · intro hit
    have na : ¬ Origin Q a := by
      intro z
      apply d.detect x _ t hit
      rintro k (r|r) v
      · exact z k ((s k r).mpr v)
      · exact d.origin k ((h k r).mpr v)
    exact (rows na t).mpr hit
  · exact fun hit => (rows (fun z => z t hit) t).mp hit

theorem PencilSketch.low (x : X) : Radial Q e x ↔ Same Q f o x := by
  refine ⟨d.bottom,?_⟩
  intro h
  obtain ⟨_,r,s⟩ := d.read x
  exact (d.identify r s h).symm ▸ r

theorem PencilSketch.split (ra : Radial Q e a) : a=o ∨ ¬ Origin Q a := by
  obtain ⟨_,j,u⟩ := d.slide
  obtain ⟨y,v⟩ := j.total a
  have h := link (d.bottom ra) (j.along v)
  rcases (d.low y).mpr h with rfl|away
  · exact .inl (d.identify (zero_axis d.origin) ((j.compare d.unit u v).mpr ident) (d.bottom ra))
  · right
    intro z
    obtain rfl := d.pin z
    have eq := d.identify (.inl rfl) ((j.compare d.unit u v).mp ident) h
    exact d.unit fun t g => away ⟨_,g,eq.symm ▸ g⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativePolarTransportRegenerate -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation
open AreaLaw
variable {X : Type} {Q P : X → X → Prop}
variable {e f g k x z o a d r t u v : X}
variable {n h : X}
variable {M : X → X → Prop}

theorem spine_under (g : Equivalent Q P) (p : Spine Q e f o) : Spine P e f o := by
  have carry {M} (m : Bridge Q Q M) : Bridge P P M :=
    ⟨m.left,m.right,fun u v => (g _ _).symm.trans ((m.edge u v).trans (g _ _))⟩
  refine ⟨(g.origin _).mp p.origin,fun h => p.pin ((g.origin _).mpr h),
    fun h => p.unit ((g.origin _).mpr h),
    fun x => (g.radial _ _).symm.trans ((p.low x).trans (g.same _ _ _)),?_,?_,?_,?_,?_,?_⟩
  · exact fun r n x => (g.radial _ _).symm.trans
      ((p.pencil ((g.radial _ _).mpr r) (fun a => n ((g.origin _).mp a)) x).trans (g.radial _ _))
  · exact fun r h => (g _ _).mp (p.reverse ((g.radial _ _).mpr r) ((g _ _).mpr h))
  · obtain ⟨_,d,ef,fe,fix⟩ := p.exchange
    exact ⟨_,carry d,ef,fe,fun k r => fix
      ⟨(g.same _ _ _).mpr k.1,(g.same _ _ _).mpr k.2⟩ ((g.radial _ _).mpr r)⟩
  · intro x
    obtain ⟨_,_,m,t,r,back⟩ := p.orbits x
    exact ⟨_,_,carry m,t,(g.radial _ _).mp r,back⟩
  · intro x
    obtain ⟨_,_,m,t,h⟩ := p.center x
    exact ⟨_,_,⟨parallel_under g m.toParallel,fun d => (g.same _ _ _).mp (m.along d)⟩,
      t,(g.same _ _ _).mp h⟩
  · intro x r n
    obtain ⟨_,_,m,h,u,v⟩ := p.scale x ((g.radial _ _).mpr r) (fun z => n ((g.origin _).mp z))
    exact ⟨_,_,parallel_under g m,(g.origin _).mp h,u,v⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar

/-! ## NativeRelationalFrameDetection -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x : X}

theorem detects_spine (p : Spine Q e f o) : Detects Q e f := by
  intro x g
  have s : Same Q e x o := fun t r => ⟨fun h => (g t (.inl r) h).elim,
    fun h => (p.origin t h).elim⟩
  have u : Same Q f x o := fun t r => ⟨fun h => (g t (.inr r) h).elim,
    fun h => (p.origin t h).elim⟩
  exact fun t h => p.origin t ((p.separate s u t).mp h)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeRoleSiteRead -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f x y o a b : X}
variable {M D : X → X → Prop}

def CentredReading (Q : X → X → Prop) (e o x : X) :=
  ∃ a, Same Q e a x ∧ (Radial Q e x → x=a) ∧
    (a=o ∨ ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e a ∧ ∀ b, M e b → b=a)

structure WeakSite (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  reverse : ∀ {x y}, Same Q f o x → Q x y → Q y x
  thin : Thin Q
  exchange : ExchangeAxes Q e f
  zero : ∀ {x}, Same Q f o x → Same Q e o x → x=o
  unit : ∀ {x}, SameRow Q x e → x=e
  read : ∀ x, CentredReading Q e o x
  sweep : ∀ x, Same Q e e x → ∃ D y, Bridge Q Q D ∧ D x y ∧ Same Q f o y

end

/-! ## NativeRoleSiteLive -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g j k x z o b r t v l d m : X}
variable {M : X → X → Prop}

theorem WeakSite.low (g : WeakSite Q e f o) (m : Slide Q f M) (me : M o e)
    (ne : ¬ Origin Q e) (h : ImagePoint Q e o x) : Same Q f o x := by
  obtain ⟨_,d,ef,_⟩ := g.exchange
  have nf : ¬ Origin Q f := fun hf => ne ((d.origin ef).mpr hf)
  rcases h with rfl|⟨_,j,k,l⟩
  · exact ident
  exact (j.compare nf k l).mp (m.along me)

theorem WeakSite.pin (g : WeakSite Q e f o) (m : Slide Q f M) (me : M o e)
    (ne : ¬ Origin Q e) (l : Same Q f o x) (h : Same Q e e x) : x=e := by
  obtain ⟨b,r⟩ := m.onto x
  have bo := g.zero (link l (flip (m.along r))) ((m.compare ne me r).mpr h)
  subst b
  apply g.unit
  intro t
  constructor
  · intro v
    have nt : ¬ Origin Q t := fun z => z x (g.reverse l v)
    exact ((m.compare nt r me).mp ident t (.inl rfl)).mp v
  intro v
  have nt : ¬ Origin Q t := fun z => z e (g.reverse (m.along me) v)
  exact ((m.compare nt r me).mp ident t (.inl rfl)).mpr v

end

/-! ## NativeStateSymmetrySketchCore -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open PencilMoves (zero_axis)
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g j k x y z o a r s t u v : X}
variable {h : X}
variable {M : X → X → Prop}

def CommonNeighbor (Q : X → X → Prop) (x y : X) := ∃ t, Q x t ∧ Q y t

def WeakPivotMoves (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → ¬ Origin Q a →
    ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e a ∧
      ∀ x y, M x y → (¬ CommonNeighbor Q e x ↔ ¬ CommonNeighbor Q a y)

structure WeakSketch (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  unit : ¬ Origin Q e
  reverse : ∀ {a x}, Radial Q e a → Q a x → Q x a
  axis : DistinctAxis Q e
  detect : Detects Q e f
  exchange : ExchangeAxes Q e f
  orbits : Homogeneous Q e
  slide : ∃ M, Slide Q f M ∧ M o e
  read : ∀ x, ∃ a, Radial Q e a ∧ Same Q e a x
  move : WeakPivotMoves Q e o

variable (d : WeakSketch Q e f o)
include d

theorem WeakSketch.upright : ¬ Origin Q f := by
  obtain ⟨_,g,h,_⟩ := d.exchange
  exact fun z => d.unit ((g.origin h).mpr z)

theorem WeakSketch.symm (x y : X) (hit : Q x y) : Q y x := by
  obtain ⟨_,_,g,dx,rx⟩ := d.orbits.transitive x
  obtain ⟨_,dy⟩ := g.left y
  exact (g.edge dy dx).mpr (d.reverse rx ((g.edge dx dy).mp hit))

theorem WeakSketch.pin (hx : Origin Q x) : x=o :=
  d.axis (zero_axis d.origin) fun _ =>
    ⟨fun g => (hx _ g).elim,fun g => (d.origin _ g).elim⟩

theorem WeakSketch.bottom (ra : Radial Q e a) : Same Q f o a := by
  intro t rt
  refine ⟨fun g => (d.origin _ g).elim,fun g => ?_⟩
  obtain ⟨_,m,mo,ma,_⟩ := d.move a ra (fun z => z t g)
  obtain ⟨_,j,u⟩ := d.slide
  exact ((m.compare d.upright mo ma).mp (j.along u) t rt).mpr g

theorem WeakSketch.identify (ra : Radial Q e a) (s : Same Q e a x) (h : Same Q f o x) : x=a := by
  have rows (na : ¬ Origin Q a) : SameRow Q a x := by
    obtain ⟨_,m,mo,ma,_⟩ := d.move a ra na
    obtain ⟨_,j,u⟩ := d.slide
    exact detects_row d.detect d.symm d.origin d.unit d.upright
      (parallel_join j.toParallel (parallel_reverse m)) ⟨e,u,ma⟩ s (link (flip (d.bottom ra)) h)
  apply d.axis ra
  intro t
  constructor
  · intro hit
    have na : ¬ Origin Q a := by
      intro z
      apply d.detect x _ t hit
      rintro k (r|r) v
      · exact z k ((s k r).mpr v)
      · exact d.origin k ((h k r).mpr v)
    exact (rows na t).mpr hit
  · exact fun hit => (rows (fun z => z t hit) t).mp hit

theorem WeakSketch.low (x : X) : Radial Q e x ↔ Same Q f o x := by
  refine ⟨d.bottom,?_⟩
  intro h
  obtain ⟨_,r,s⟩ := d.read x
  exact (d.identify r s h).symm ▸ r

theorem WeakSketch.split (ra : Radial Q e a) : a=o ∨ ¬ Origin Q a := by
  obtain ⟨_,j,u⟩ := d.slide
  obtain ⟨y,v⟩ := j.total a
  have h := link (d.bottom ra) (j.along v)
  rcases (d.low y).mpr h with rfl|away
  · exact .inl (d.identify (zero_axis d.origin) ((j.compare d.unit u v).mpr ident) (d.bottom ra))
  · right
    intro z
    obtain rfl := d.pin z
    have eq := d.identify (.inl rfl) ((j.compare d.unit u v).mp ident) h
    exact d.unit fun t g => away ⟨_,g,eq.symm ▸ g⟩

end

/-! ## NativePolarReturnDisjoint -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g j k x y z w o a t u : X}
variable {n : X}
variable {M : X → X → Prop}
variable (d : MotionSketch Q e f o)
include d

theorem MotionSketch.transfer (ia : ImagePoint Q e o a) :
    ∃ M, Generation.Parallel Q M ∧ M o a := by
  rcases ia with rfl|⟨_,m,_,ma⟩
  · exact ⟨_,unchanged Q,rfl⟩
  obtain ⟨_,j,u⟩ := d.slide
  exact ⟨_,chain_parallel j.toParallel m,e,u,ma⟩

theorem MotionSketch.split_pair (ia : ImagePoint Q e o a) (ix : ImagePoint Q e o x) :
    a=x ∨ ¬ CommonNeighbor Q a x := by
  obtain ⟨_,j,ja⟩ := d.transfer ia
  obtain ⟨y,jx⟩ := j.onto x
  have iy := (d.low y).mpr ((j.compare d.upright ja jx).mpr (link (flip (d.bottom ia)) (d.bottom ix)))
  rcases iy with hy|⟨_,n,no,ny⟩
  · subst y
    exact .inl (d.unique ia ix ((j.compare d.unit ja jx).mp ident))
  right
  rintro ⟨t,h,k⟩
  have nt : ¬ Origin Q t := fun z => z a (d.symm _ _ h)
  have same : Same Q t a x := by
    intro w rw
    exact ⟨fun g => (rw.resolve_right (fun miss => miss ⟨a,d.symm _ _ h,d.symm _ _ g⟩)) ▸ k,
      fun g => (rw.resolve_right (fun miss => miss ⟨x,d.symm _ _ k,d.symm _ _ g⟩)) ▸ h⟩
  have zero := (n.compare nt no ny).mpr ((j.compare nt ja jx).mpr same)
  have stop : Same Q t o a := by
    rcases ia with z|⟨_,m,mo,ma⟩
    · exact z.symm ▸ (ident : Same Q t o o)
    exact (m.compare nt mo ma).mp zero
  exact d.origin t ((stop t (.inl rfl)).mpr h)

theorem MotionSketch.radial (ix : ImagePoint Q e o x) : Radial Q e x :=
  d.split_pair (image_self Q e o) ix

end

/-! ## NativePolarReturnPencilAxis -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g k x y z w o a b r s t v : X}
variable {n h : X}
variable {M D : X → X → Prop}
variable (d : PencilSketch Q e f o)
include d

theorem PencilSketch.image (m : Generation.Parallel Q M) (mo : M o o) (mx : M x y)
    (rx : Radial Q e x) : Radial Q e y :=
  (d.low _).mpr ((m.compare d.upright mo mx).mp (d.bottom rx))

theorem PencilSketch.only_unit (rb : Radial Q e b) (away : ¬ CommonNeighbor Q e x)
    (h : Same Q b e x) : False := by
  have miss : ¬ Q b e := by
    intro v
    have g := d.symm _ _ v
    exact away ⟨b,g,(h _ (.inl rfl)).mp g⟩
  apply d.unit
  intro t hit
  obtain ⟨y,ry,ty⟩ := d.read t
  have ey := d.symm _ _ ((ty e (.inl rfl)).mpr (d.symm _ _ hit))
  have r : Radial Q b y := by
    right
    rintro ⟨w,bw,yw⟩
    obtain ⟨z,rz,wz⟩ := d.read w
    have bz := d.symm _ _ ((wz b rb).mpr (d.symm _ _ bw))
    have zy := (wz y ry).mpr (d.symm _ _ yw)
    exact miss (rz.resolve_right (fun no => no ⟨y,ey,zy⟩) ▸ bz)
  exact away ⟨y,ey,(h _ r).mp ey⟩

theorem PencilSketch.inclusion (ra : Radial Q e a) (na : ¬ Origin Q a)
    (rx : Radial Q e x) : Radial Q a x := by
  obtain ⟨_,m,mo,ma⟩ := d.move a ra na
  obtain ⟨y,my⟩ := m.onto x
  rcases d.image (parallel_reverse m) mo my rx with eq|away
  · subst y
    exact .inl (d.identify ra ((m.compare d.unit ma my).mp ident) (d.bottom rx)).symm
  right
  rintro ⟨t,at',xt⟩
  obtain ⟨b,rb,s⟩ := d.read t
  have ab := d.symm _ _ ((s a ra).mpr (d.symm _ _ at'))
  have xb := d.symm _ _ ((s x rx).mpr (d.symm _ _ xt))
  have nb : ¬ Origin Q b := fun z => z a (d.symm _ _ ab)
  apply d.only_unit rb away
  apply (m.compare nb ma my).mpr
  intro w rw
  exact ⟨fun g => (rw.resolve_right (fun no => no ⟨a,d.symm _ _ ab,d.symm _ _ g⟩)) ▸ xb,
    fun g => (rw.resolve_right (fun no => no ⟨x,d.symm _ _ xb,d.symm _ _ g⟩)) ▸ ab⟩

theorem PencilSketch.pin_bridge (g : Bridge Q Q D) : D o o := by
  obtain ⟨_,t⟩ := g.left o
  exact d.pin ((g.origin t).mp d.origin) ▸ t

theorem PencilSketch.dual_silent (ny : ¬ Origin Q y) (hy : Same Q e o y)
    (hx : Same Q y o x) : Same Q f o x := by
  obtain ⟨_,g,ef,fe,_⟩ := d.exchange
  obtain ⟨_,gy⟩ := g.left y
  obtain ⟨_,gx⟩ := g.left x
  have oo := d.pin_bridge g
  have r := (d.low _).mpr (g.same ef oo gy hy)
  have n := fun h => ny ((g.origin gy).mpr h)
  exact g.flip.same fe oo gx (fun k rk => g.same gy oo gx hx k (d.inclusion r n rk))

end

/-! ## NativePolarReturnPencilCross -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g j k x y z w o a b r s t u v l : X}
variable {h : X}
variable {A B : X → X → X → Prop}
variable {M N : X → X → Prop}
variable (d : PencilSketch Q e f o)
include d

theorem PencilSketch.align (nr : ¬ Origin Q r) (m : Slide Q r M) (my : M o y)
    (ny : ¬ Same Q e o y) (x : X) : ∃ N u, Slide Q r N ∧ N o u ∧ Same Q e u x := by
  obtain ⟨a,ra,s⟩ := d.read x
  rcases d.split ra with eq|na
  · subst a
    refine ⟨Eq,o,⟨⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩,?_⟩,rfl,s⟩
    · rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl
    · rintro _ _ rfl
      exact ident
  obtain ⟨b,rb,t⟩ := d.read y
  have nb : ¬ Origin Q b := fun h => ny (d.pin h ▸ t)
  obtain ⟨A,l,lo,lb⟩ := d.move b rb nb
  obtain ⟨B,k,ko,ka⟩ := d.move a ra na
  have w := chain_parallel (parallel_reverse l) k
  obtain ⟨u,g⟩ := w.total y
  have s' := (w.compare d.unit (x:=b) (u:=a) ⟨e,lb,ka⟩ g).mp t
  exact ⟨_,u,via_motion (parallel_reverse w) nr m,⟨o,y,⟨o,lo,ko⟩,my,g⟩,link (flip s') s⟩

theorem PencilSketch.cross (nr : ¬ Origin Q r) (m : Slide Q r M) (my : M o y)
    (ny : ¬ Same Q e o y) : Crossing Q e r := by
  intro x z
  obtain ⟨_,_,k,ka,ax⟩ := d.align nr m my ny x
  obtain ⟨_,_,l,lb,bz⟩ := d.align nr m my ny z
  obtain ⟨w,lz⟩ := l.onto z
  have v := (l.compare d.unit lb lz).mpr bz
  obtain ⟨_,kv⟩ := k.total w
  exact ⟨_,link (flip ax) ((k.compare d.unit ka kv).mp v),
    link (flip (k.along kv)) (l.along lz)⟩

theorem PencilSketch.oblique (nx : ¬ Radial Q e x) :
    ∃ r, Crossing Q e r ∧ ∀ u v, Same Q r u v → (Q x u ↔ Q x v) := by
  obtain ⟨_,_,g,gx,rx⟩ := d.orbits.transitive x
  obtain ⟨r,gr⟩ := g.right e
  obtain ⟨y,gy⟩ := g.right f
  have nr : ¬ Origin Q r := fun h => d.unit ((g.origin gr).mp h)
  have ny : ¬ Origin Q y := fun h => d.upright ((g.origin gy).mp h)
  have go := d.pin_bridge g
  have sep : ¬ Same Q e o y :=
    fun sy => nx ((d.low _).mpr (d.dual_silent ny sy (g.flip.same gy go gx (d.bottom rx))))
  obtain ⟨_,j,ef,fe,_⟩ := d.exchange
  obtain ⟨_,m,u⟩ := d.slide
  have t := via_slide g gr (via_slide j ef m)
  refine ⟨r,d.cross nr t ⟨o,f,go,⟨o,e,d.pin_bridge j,u,fe⟩,gy⟩ sep,?_⟩
  intro u v same
  obtain ⟨_,gu⟩ := g.left u
  obtain ⟨_,gv⟩ := g.left v
  have eq := g.same gr gu gv same _ rx
  exact ⟨fun h => d.symm _ _ ((g.edge gv gx).mpr (eq.mp ((g.edge gu gx).mp (d.symm _ _ h)))),
    fun h => d.symm _ _ ((g.edge gu gx).mpr (eq.mpr ((g.edge gv gx).mp (d.symm _ _ h))))⟩

end

/-! ## NativePolarReturnPencil -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f k x z o a r s t u l : X}
variable {h : X}
variable (d : PencilSketch Q e f o)
include d

theorem PencilSketch.pencil (ra : Radial Q e a) (na : ¬ Origin Q a) (x : X) :
    Radial Q a x ↔ Radial Q e x := by
  refine ⟨?_,d.inclusion ra na⟩
  rintro (rfl|no)
  · exact ra
  apply (d.low x).mpr
  intro k rk
  refine ⟨fun h => (d.origin k h).elim,fun hit => ?_⟩
  have nx : ¬ Radial Q e x := fun r => d.origin k ((d.bottom r k rk).mpr hit)
  obtain ⟨_,cross,eq⟩ := d.oblique nx
  apply False.elim
  apply na
  intro t h
  obtain ⟨u,l,r⟩ := cross t k
  exact no ⟨u,d.symm _ _ ((l a ra).mp (d.symm _ _ h)),(eq _ _ r).mpr hit⟩

theorem PencilSketch.orbit : PencilOrbit Q e o := by
  intro x
  obtain ⟨a,ra,s⟩ := d.read x
  rcases d.split ra with rfl|na
  · exact .inl s
  obtain ⟨_,m,mo,ma⟩ := d.move a ra na
  exact .inr ⟨_,_,m,mo,ma,s⟩

theorem PencilSketch.spine : Spine Q e f o :=
  (show LocalSpine Q e f o from ⟨d.origin,fun z => d.pin z,d.unit,d.low,d.pencil,
    d.reverse,d.exchange,d.orbits,d.slide,d.orbit⟩).spine

end

/-! ## NativePolarReturnAxis -/
section
open NativeIncidencePlane (Radial)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f g i k x y o a b r s t u v l : X}
variable {n : X}
variable (d : MotionSketch Q e f o)
include d

theorem MotionSketch.axis_iff (x : X) : ImagePoint Q e o x ↔ Radial Q e x := by
  refine ⟨d.radial,?_⟩
  rintro (rfl|no)
  · exact image_self _ _ _
  apply (d.quiet x).mpr
  intro k rk ik hit
  have nx : ¬ ImagePoint Q e o x := fun v => (d.quiet x).mp v k rk ik hit
  obtain ⟨_,cross,eq⟩ := d.oblique (fun a _ b => d.split_pair a b) nx
  apply d.unit
  intro t g
  obtain ⟨u,l,r⟩ := cross t k
  exact no ⟨u,d.symm _ _ ((l e (.inl rfl)).mp (d.symm _ _ g)),(eq _ _ r).mpr hit⟩

theorem MotionSketch.distinct : DistinctAxis Q e := by
  intro x y rx h
  have ix := (d.axis_iff x).mpr rx
  have iy := (d.quiet y).mpr (fun t r i g => (d.quiet x).mp ix t r i ((h t).mp g))
  exact d.unique iy ix (fun t _ => h t)

theorem MotionSketch.detects : Detects Q e f := by
  intro x n
  have b := (d.quiet x).mpr (fun _ r _ => n _ (.inr r))
  have eq := d.unique b (.inl rfl) (fun t r => ⟨fun h => (n t (.inl r) h).elim,
    fun h => (d.origin t h).elim⟩)
  exact eq.symm ▸ d.origin

theorem MotionSketch.pencil_data : PencilSketch Q e f o := by
  refine ⟨d.origin,d.unit,fun r => d.reverse ((d.axis_iff _).mpr r),d.distinct,d.detects,
    d.exchange,?_,d.slide,?_,?_⟩
  · intro x
    obtain ⟨_,_,g,t,r,s⟩ := d.orbits x
    exact ⟨_,_,g,t,d.radial r,s⟩
  · intro x
    obtain ⟨_,s,k,_⟩ := d.read x
    exact ⟨_,d.radial s,k⟩
  intro a r n
  exact ((d.axis_iff _).mpr r).resolve_left (fun h => n (h.symm ▸ d.origin))

theorem MotionSketch.spine : Spine Q e f o := d.pencil_data.spine

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativeGenerationDilation -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
variable {X : Type} {Q : X → X → Prop} {e f u : X}

theorem Frame.movements_of_orbit (h : Frame Q e f) (sw : Sweep Q e)
    (s : Slides Q) (four : Four Q) (maps : ParallelOrbit Q e) : Movements Q e := by
  have u := ShiftFrame.mk h (reversible_of_origin h.origin s four)
  exact u.movements_of_column sw (u.columns_of_parallel maps)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation

/-! ## NativeGenerationFrameSweep -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same Corner Grid)
variable {X : Type} {Q S : X → X → Prop} {e f o a b x y z k : X}

namespace Frame
variable (h : Frame Q e f) (m : Movements Q e)
include h

omit h in
theorem transfer_high (d : Bridge Q Q S) (s : S e f)
    (fix : ∀ {k x}, Corner Q e f k → Radial Q k x → S x x)
    (g : Grid Q e f a b x) (sv : S b y) : Same Q f x y := by
  obtain ⟨_,_,c,r,bw,xw⟩ := g.2.2.2
  exact link xw (flip (d.same s sv (fix c r) bw))

theorem height (gx : Grid Q e f a b x) (gy : Grid Q e f k b y) : Same Q f x y := by
  obtain ⟨_,d,s,fix⟩ := h.swap
  obtain ⟨_,v⟩ := d.left b
  exact link (transfer_high d s fix gx v) (flip (transfer_high d s fix gy v))

include m

theorem rows (gx : Grid Q e f a b x) (gy : Grid Q e f a b y) : SameRow Q x y :=
  h.rank m (link (flip gx.2.2.1) gy.2.2.1) (h.height gx gy)

theorem strip (ho : Origin Q o) (g : Grid Q e f a o x) : x=a :=
  h.axis g.1 (h.rows m g (h.on_axis ho g.1))

theorem axis_of_low (ho : Origin Q o) (low : Same Q f o x) : Radial Q e x := by
  obtain ⟨_,_,g⟩ := h.cover x
  have eq := h.axis g.1 (h.rank m (flip g.2.2.1) (link (flip low) (h.low ho g.1)))
  exact eq.symm ▸ g.1

theorem pull (d : Bridge Q Q S) (s : S e f)
    (fix : ∀ {k x}, Corner Q e f k → Radial Q k x → S x x)
    (ho : Origin Q o) (g : Grid Q e f o b x) : S b x := by
  obtain ⟨y,t,_,ry⟩ := d.ray s g.2.1
  have rows := h.rank m (link (flip g.2.2.1) (h.vertical ho ry)) (transfer_high d s fix g t)
  obtain ⟨u,su⟩ := d.right x
  have same : SameRow Q u b := by
    intro z
    obtain ⟨_,sz⟩ := d.left z
    exact (d.edge su sz).trans ((rows _).trans (d.edge t sz).symm)
  exact h.axis g.2.1 same ▸ su

theorem calibration (ho : Origin Q o) (gx : Grid Q e f o a x) (gy : Grid Q e f o b y) :
    Q x y ↔ Q a b := by
  obtain ⟨_,d,s,fix⟩ := h.swap
  exact (d.edge (h.pull m d s fix ho gx) (h.pull m d s fix ho gy)).symm

theorem horizontal (rx : Radial Q e x) (nx : ¬ Origin Q x) (r : Radial Q x y) :
    Radial Q e y := by
  obtain ⟨_,d,s,_⟩ := h.swap
  obtain ⟨o,ho⟩ := h.origin
  obtain ⟨_,so⟩ := d.left o
  have hu := (d.origin so).mp ho
  obtain ⟨_,sx⟩ := d.right x
  obtain ⟨_,sy,_,ry⟩ := d.flip.ray sx r
  have low := d.flip.same s so sx (h.low hu rx)
  have along := h.along ho (fun hz => nx ((d.origin sx).mp hz)) low ry
  exact h.axis_of_low m hu (d.same s so sy along)

theorem split (r : Radial Q e a) : Origin Q a ∨ ¬ Origin Q a := by
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,t⟩ := m.shifts
  obtain ⟨y,u⟩ := t.total e a
  have low := t.compatible h.upright ident (h.low ho r) (t.zero ho e).2 u
  rcases h.axis_of_low m ho (link (h.low ho (.inl rfl)) low) with eq|apart
  · left
    rw [← eq] at u
    have zero := t.back h.unit (t.zero ho e).2 u ident
    exact fun z hit => ho _ ((h.rank m zero (h.low ho r) z).mpr hit)
  · right
    intro ha
    have same := t.compatible h.unit ident ident (t.zero ha e).2 u
    have eq := h.axis (.inl rfl) (h.rank m (flip same) (flip low))
    exact h.unit fun z hit => apart ⟨z,hit,eq.symm ▸ hit⟩

theorem column (s : Same Q e e x) : ¬ Origin Q x := by
  intro hx
  have eq := h.axis (.inl rfl) (h.rank m (flip s) (h.low hx (.inl rfl)))
  exact h.unit (eq ▸ hx)

theorem transitive (sw : Sweep Q e) : Direction.Transitive Q e := by
  intro x
  obtain ⟨a,_,g⟩ := h.cover x
  rcases h.split m g.1 with ho|ne
  · obtain ⟨_,d,s,fix⟩ := h.swap
    have v := h.pull m d s fix ho g
    exact ⟨_,_,d.flip,v,g.2.1⟩
  · obtain ⟨y,_,gy,r,_⟩ := h.projection _ _ _ _ g (fun h => ne h.1) (.inl rfl)
    obtain ⟨_,_,d,sy,ry⟩ := sw y gy.2.2.1
    obtain ⟨_,sx,_,rx⟩ := d.ray sy r
    exact ⟨_,_,d,sx,h.horizontal m ry (fun hz => h.column m gy.2.2.1 ((d.origin sy).mpr hz)) rx⟩

theorem symmetric (sw : Sweep Q e) (x y : X) (q : Q x y) : Q y x := by
  obtain ⟨_,_,d,sx,r⟩ := h.transitive m sw x
  obtain ⟨_,sy⟩ := d.left y
  exact (d.edge sy sx).mpr (h.reverse r ((d.edge sx sy).mp q))

theorem incidence (sw : Sweep Q e) : Seed.Incidence Q e f := by
  have sym := h.symmetric m sw
  refine ⟨h.origin,h.unit,h.normal,h.projection,h.cover,fun _ _ _ => h.strip m,?_,
    fun _ _ _ => ⟨sym _ _,sym _ _⟩,fun ho => h.calibration m ho,?_⟩
  · intro a b x y gx gy
    have rows := h.rows m gx gy
    exact ⟨rows,fun t => ⟨fun v => sym _ _ ((rows t).mp (sym _ _ v)),
      fun v => sym _ _ ((rows t).mpr (sym _ _ v))⟩⟩
  · intro x y z xy xz ray
    exact ray.resolve_right (fun no => no ⟨x,sym _ _ xy,sym _ _ xz⟩)

end Frame

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation

/-! ## NativePencilOrbitGrid -/
section
open NativeIncidencePlane (Origin Radial Grid)
open AreaLaw
open NativeIncidencePlane (Same)
variable {X : Type} {Q : X → X → Prop}
variable {e f g x y z w o a b c d r s t u v : X}
variable {n h : X}
variable (p : Spine Q e f o)
include p

theorem Spine.cover (x : X) : ∃ a b, Grid Q e f a b x := by
  obtain ⟨_,d,ef,_,fix⟩ := p.exchange
  obtain ⟨y,yx⟩ := d.right x
  obtain ⟨_,a,h⟩ := p.read x
  obtain ⟨_,b,g⟩ := p.read y
  obtain ⟨_,_,c,r,s⟩ := p.diag_point b
  exact ⟨_,_,a,b,h,_,_,c,r,s,d.same ef yx (fix c r) (link (flip g) s)⟩

theorem Spine.labels (gx : Grid Q e f a b x) (gy : Grid Q e f a b y) : SameRow Q x y := by
  obtain ⟨_,d,ef,_,fix⟩ := p.exchange
  obtain ⟨_,bv⟩ := d.left b
  exact p.separate (link (flip gx.2.2.1) gy.2.2.1)
    (link (Frame.transfer_high d ef fix gx bv) (flip (Frame.transfer_high d ef fix gy bv)))

theorem Spine.height (gx : Grid Q e f a b x) (gy : Grid Q e f c t y)
    (rows : SameRow Q x y) : b=t := by
  obtain ⟨_,d,ef,_,fix⟩ := p.exchange
  obtain ⟨_,bv⟩ := d.left b
  obtain ⟨_,tw⟩ := d.left t
  have same := link (flip (Frame.transfer_high d ef fix gx bv))
    (link (show Same Q f x y from fun u _ => rows u) (Frame.transfer_high d ef fix gy tw))
  exact p.axis_unique gx.2.1 gy.2.1 (d.flip.same ef bv tw same)

theorem Spine.live_grid (gx : Grid Q e f a b x) (nd : ¬ (Origin Q a ∧ Radial Q f x)) :
    ¬ Same Q e o x := by
  intro u
  have h := p.silent gx.1 (link u (flip gx.2.2.1))
  obtain ⟨_,r,s⟩ := (p.vertical x).mp u
  exact p.thin s fun eq => nd ⟨h.symm ▸ p.origin,eq ▸ r⟩

theorem Spine.projection : Projection Q e f := by
  intro a b z t gz n rt
  have h := p.live_grid gz n
  obtain ⟨u,r,s⟩ := p.slice h rt
  obtain ⟨_,c,gu⟩ := p.cover u
  obtain rfl := p.axis_unique gu.1 rt (link gu.2.2.1 (flip s))
  refine ⟨u,c,gu,swap_radial r,?_⟩
  intro w d v gw gv t'
  exact (p.height gu gv (p.slice_unique h (p.labels gz gw) r (swap_radial t')
    (link (flip s) gv.2.2.1))).symm

end

/-! ## NativePencilOrbitPlane -/
section
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f x o d r : X}
variable {h : X}
variable (p : Spine Q e f o)
include p

theorem Spine.frame : Generation.Frame Q e f := by
  obtain ⟨_,d,ef,_,fix⟩ := p.exchange
  exact ⟨⟨_,p.origin⟩,⟨f,p.upright,fun _ r h => p.origin _ ((p.high _ r).mpr h)⟩,
    p.projection,p.cover,fun h => p.detect h,fun r => p.axis r,
    fun r => p.reverse r,_,d,ef,fix⟩

theorem Spine.sweep : Sweep Q e := fun x _ => p.orbits.transitive x

theorem Spine.moves : Movements Q e :=
  p.frame.movements_of_orbit p.sweep p.slides p.four p.scale

theorem Spine.incidence : Seed.Incidence Q e f := p.frame.incidence p.moves p.sweep

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## PolarSpectralProject -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral
open Seed Direction Generation AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
variable {X : Type} {e f o : X}
variable {Q : X → X → Prop} {a b x y z : X}
variable {s : X}

theorem polar_spectral_swap (p : Spine Q e f o) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q y x z := by
  obtain ⟨_,_,_,_,_,_,gx,gy,a,b,gz⟩ := (p.incidence.intrinsic_sum p.moves _ _ _).mpr s
  have op := Seed.moves p.incidence p.moves
  exact (p.incidence.intrinsic_sum p.moves _ _ _).mp
    ⟨_,_,_,_,_,_,gy,gx,op.commute p.origin a,op.commute p.origin b,gz⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarSpectral

/-! ## NativeAntipodeDecompose -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f x y w o r : X}
variable (p : Spine Q e f o)
include p

theorem gap_displace (x y : X) : ∃ w, IntrinsicSum Q y w x := by
  obtain ⟨_,r⟩ := (p.incidence.point_sum p.moves).onto y x
  exact ⟨_,(p.incidence.intrinsic_sum p.moves _ _ _).mp r⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## NativePencilOrbitAddition -/
section
open Seed Direction Generation
variable {X : Type} {Q : X → X → Prop}
variable {e f x y w o a b : X}
open NativeIncidencePlane (Plus AddPoint)
variable {c d u v t : X}

theorem Spine.plus_medial (p : Spine Q e f o) (ab : Plus Q e f a b u) (cd : Plus Q e f c d v)
    (ac : Plus Q e f a c w) (bd : Plus Q e f b d t) (wt : Plus Q e f w t y) :
    Plus Q e f u v y := by
  obtain ⟨ru,l,k,gl,ck,lu⟩ := ab
  obtain ⟨rv,r,j,gr,cj,rv'⟩ := cd
  obtain ⟨ry,s,h,gs,ch,sy⟩ := wt
  have add : AddPoint Q e f l r s := ⟨_,_,_,_,_,_,gl,gr,ac,bd,gs⟩
  have m := p.incidence
  exact m.compare p.moves (m.point_sum p.moves).toProbeSum p.origin ck ru rv ry
    (flip lu) (flip (m.change_corner cj ck rv')) (flip (m.change_corner ch ck sy)) add

theorem Spine.plus_assoc (p : Spine Q e f o) (ab : Plus Q e f a b u) (bc : Plus Q e f b c v)
    (uc : Plus Q e f u c x) (av : Plus Q e f a v y) : x=y := by
  have m := Seed.moves p.incidence p.moves
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr ab).1
  have rc := ((p.incidence.projective_plus p.moves _ _ _).mpr bc).2.1
  have oc := m.commute p.origin (m.plus_zero rc p.origin)
  exact p.incidence.single p.moves uc (p.plus_medial ab oc (m.plus_zero ra p.origin) bc av)

end

/-! ## NativePencilOrbitCancel -/
section
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Times Corner)
variable {X : Type} {Q S : X → X → Prop} {e f o a b c d x y z t : X}
variable (p : Spine Q e f o)
include p

theorem Spine.exchange_grid (g : Bridge Q Q S) (ef : S e f) (fe : S f e)
    (fix : ∀ {k x}, Corner Q e f k → Radial Q k x → S x x)
    (gx : Grid Q e f a b x) (xy : S x y) : Grid Q e f b a y := by
  obtain ⟨_,_,ck,rv,bv,xv⟩ := gx.2.2.2
  obtain ⟨_,_,cl,rw,aw⟩ := p.diag_point gx.1
  exact ⟨gx.2.1,gx.1,link bv (flip (g.same fe xy (fix ck rv) xv)),
    _,_,cl,rw,aw,g.same ef xy (fix cl rw) (link (flip gx.2.2.1) aw)⟩

theorem Spine.exchange_ray (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (r : Radial Q x y) : ∃ u v, Grid Q e f b a u ∧ Grid Q e f d c v ∧ Radial Q u v := by
  obtain ⟨_,g,ef,fe,fix⟩ := p.exchange
  obtain ⟨_,xu⟩ := g.left x
  obtain ⟨_,yv,_,uv⟩ := g.ray xu r
  exact ⟨_,_,p.exchange_grid g ef fe fix gx xu,p.exchange_grid g ef fe fix gy yv,uv⟩

theorem Spine.horizontal_section (x z t : X) : Times Q e f x z t ↔
    ∃ u v, Grid Q e f z e u ∧ Grid Q e f t x v ∧ Radial Q v u := by
  constructor
  · rintro ⟨_,_,gv,gu,r⟩
    obtain ⟨_,_,hu,hv,s⟩ := p.exchange_ray gu gv r
    exact ⟨_,_,hu,hv,swap_radial s⟩
  · rintro ⟨_,_,gu,gv,r⟩
    obtain ⟨_,_,hv,hu,s⟩ := p.exchange_ray gv gu r
    exact ⟨_,_,hv,hu,swap_radial s⟩

theorem Spine.divide_right (rz : Radial Q e z) (nz : ¬ Origin Q z) (rt : Radial Q e t) :
    ∃ x, Radial Q e x ∧ Times Q e f x z t ∧ ∀ y, Times Q e f y z t → y=x := by
  obtain ⟨u,gu⟩ := p.incidence.make p.moves rz (.inl rfl)
  obtain ⟨v,x,gv,r,single⟩ := p.projection _ _ _ t gu (fun a => nz a.1) rt
  refine ⟨x,gv.2.1,(p.horizontal_section _ _ _).mpr ⟨u,v,gu,gv,r⟩,?_⟩
  intro y prod
  obtain ⟨_,_,hu,hv,s⟩ := (p.horizontal_section _ _ _).mp prod
  exact single _ _ _ hu hv s

theorem Spine.cancel_right (nz : ¬ Origin Q z) (h : Times Q e f x z t)
    (j : Times Q e f y z t) : x=y := by
  obtain ⟨_,_,gx,gz,_⟩ := id h
  obtain ⟨_,_,_,single⟩ := p.divide_right gz.2.1 nz gx.2.1
  exact (single _ h).trans (single _ j).symm

end

/-! ## NativePencilOrbitCompact -/
section
open Seed Direction Generation
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f x w o : X}
open AreaLaw
variable (p : Spine Q e f o)
include p

theorem Spine.unit_pair (rx : Radial Q e x) : Projective.pairing Q e x e x := by
  refine ⟨rx,?_⟩
  rintro s v ⟨rs,_,w,d,ds,dw,rows⟩
  have eq := p.incidence.unique p.origin rs (d.ray dw) (d.compatible p.unit ident ds dw)
  have ev : v = w := p.axis (d.ray dw) (fun t => (rows t).symm)
  rw [eq,ev]

end

/-! ## NativePencilOrbitContact -/
section
open Seed Direction Generation
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop}
variable {e f x o a : X}
open NativeIncidencePlane (Times)
variable {M : X → X → Prop} {v : X}

theorem Spine.parallel_axis (p : Spine Q e f o) (m : Generation.Parallel Q M) (mo : M o o)
    (rx : Radial Q e x) (mx : M x v) : Radial Q e v :=
  (p.low v).mpr ((m.compare p.upright mo mx).mp ((p.low x).mp rx))

theorem Spine.parallel_product (p : Spine Q e f o) (m : Generation.Parallel Q M)
    (mo : M o o) (ma : M e a) (rx : Radial Q e x) (mx : M x v) : Times Q e f a x v := by
  have h : ShiftFrame Q e f := ⟨p.frame,p.moves.shifts⟩
  have c : ColumnMap Q e f M := by
    refine ⟨m.total,⟨o,p.origin,mo⟩,?_⟩
    intro k _ _ _ _ col s l r
    have nk := col.elim (fun eq => eq.symm ▸ p.upright) h.column_nonzero
    exact (m.compare nk l r).mp s
  have ra := p.parallel_axis m mo (.inl rfl) ma
  have rv := p.parallel_axis m mo rx mx
  exact p.incidence.product p.moves (h.dilation p.sweep c)
    ⟨ra,a,ma,fun _ => Iff.rfl⟩ rx ⟨h.axis_chain rx rv,v,mx,fun _ => Iff.rfl⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## NativePencilOrbitDistribute -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Same Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f o x a b c u v w : X}

theorem right_dist (p : Spine Q e f o) (s : Plus Q e f a b c)
    (ax : Times Q e f a x u) (bx : Times Q e f b x v) (cx : Times Q e f c x w) :
    Plus Q e f u v w := by
  obtain ⟨A,z,ga,gz,ra⟩ := ax
  obtain ⟨B,_,gb,gz',rb⟩ := bx
  obtain ⟨C,_,gc,gz'',rc⟩ := cx
  obtain ⟨k,nk,test⟩ := p.perp z
  have off : ¬ Aligned Q k e :=
    fun h => p.live (link ((p.aligned_probe nk p.unit h o z).mp test) (flip gz.2.2.1))
  have silent {y d} (gy : Grid Q e f e x y) (r : Radial Q y d) : Same Q k o d := by
    have ny : ¬ Origin Q y := fun h => p.live (link (fun t _ =>
      ⟨fun hit => (p.origin t hit).elim,fun hit => (h t hit).elim⟩) (flip gy.2.2.1))
    exact p.on_ray nk ny (link test (fun t _ => p.labels gz gy t)) r
  obtain ⟨_,h⟩ := p.moves.shifts
  obtain ⟨D,out⟩ := h.total A B
  obtain ⟨_,_,gd⟩ := p.cover D
  obtain ⟨ab,uv⟩ := p.incidence.sum_coords p.moves h.toProbeSum ga gb gd out
  obtain rfl := p.incidence.single p.moves ab s
  have sd := h.compatible nk (silent gz ra) (silent gz' rb) (h.zero p.origin o).1 out
  have rows := p.separates nk p.unit off (link (flip sd) (silent gz'' rc))
    (link (flip gd.2.2.1) gc.2.2.1)
  exact p.height gd gc rows ▸ uv

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine

/-! ## NativePencilOrbitGroupCore -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Times Inverse)
open PencilMoves (zero_axis cancel_factor)
variable {X : Type} {Q M : X → X → Prop} {e f o x y z t a : X}

theorem product_axes (xy : Times Q e f x y z) : Radial Q e x ∧ Radial Q e y := by
  obtain ⟨_,_,gx,gy,_⟩ := xy
  exact ⟨gx.1,gy.2.1⟩

namespace Spine
variable (p : Spine Q e f o)
include p

theorem row_zero (rx : Radial Q e x) : Grid Q e f x o x := by
  obtain ⟨k,ck⟩ := p.corner
  exact ⟨rx,zero_axis p.origin,ident,k,o,ck,zero_axis p.origin,ident,flip ((p.low _).mp rx)⟩

theorem times_zero_right (rx : Radial Q e x) : Times Q e f x o o :=
  ⟨x,e,p.row_zero rx,p.row_zero (.inl rfl),rx⟩

theorem times_zero_left (rx : Radial Q e x) : Times Q e f o x o := by
  obtain ⟨_,g⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) rx
  exact ⟨o,_,p.row_zero (zero_axis p.origin),g,zero_axis p.origin⟩

theorem unit_left (rx : Radial Q e x) : Times Q e f e x x := by
  obtain ⟨_,g⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) rx
  exact ⟨_,_,g,g,.inl rfl⟩

theorem unit_right (rx : Radial Q e x) : Times Q e f x e x := by
  rcases p.split rx with z|nz
  · obtain rfl := p.pin z
    exact p.times_zero_left (.inl rfl)
  obtain ⟨_,_,m,hz,fix,ma⟩ := p.scale x rx nz
  obtain rfl := p.pin hz
  exact p.parallel_product m fix ma (.inl rfl) ma

theorem product (rx : Radial Q e x) (ry : Radial Q e y) : ∃ z, Times Q e f x y z := by
  obtain ⟨_,d,dx⟩ := p.moves.dilations x rx
  obtain ⟨_,dy⟩ := d.total y
  exact ⟨_,p.incidence.product p.moves d dx ry dy⟩

theorem product_nonzero (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (xy : Times Q e f x y z) : ¬ Origin Q z := by
  intro hz
  obtain rfl := p.pin hz
  have ey := cancel_factor p.incidence.rays nx xy (p.times_zero_right (product_axes xy).1)
  exact ny (ey.symm ▸ p.origin)

theorem parallel_at (m : Generation.Parallel Q M) (fix : M o o)
    (mx : M e x) (xy : Times Q e f x y a) : M y a := by
  obtain ⟨_,my⟩ := m.total y
  exact p.incidence.rays.single (p.parallel_product m fix mx (product_axes xy).2 my) xy ▸ my

theorem divide_left (rx : Radial Q e x) (nx : ¬ Origin Q x) (rt : Radial Q e t) :
    ∃ y, Radial Q e y ∧ Times Q e f x y t ∧ ∀ z, Times Q e f x z t → z=y := by
  obtain ⟨_,_,m,hz,fix,mx⟩ := p.scale x rx nx
  obtain rfl := p.pin hz
  obtain ⟨_,my⟩ := m.onto t
  have ry := p.parallel_axis (parallel_reverse m) fix rt my
  have xy := p.parallel_product m fix mx ry my
  exact ⟨_,ry,xy,fun _ h => cancel_factor p.incidence.rays nx h xy⟩

theorem two_sided_inverse (rx : Radial Q e x) (nx : ¬ Origin Q x) :
    ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧ Inverse Q e f x y ∧ Inverse Q e f y x ∧
      ∀ z, Inverse Q e f x z ∨ Inverse Q e f z x → z=y := by
  obtain ⟨_,_,m,hz,fix,mx⟩ := p.scale x rx nx
  obtain rfl := p.pin hz
  obtain ⟨_,my⟩ := m.onto e
  have ry := p.parallel_axis (parallel_reverse m) fix (.inl rfl) my
  have xy := p.parallel_product m fix mx ry my
  have yx := p.parallel_product (parallel_reverse m) fix my rx mx
  refine ⟨_,ry,?_,xy,yx,fun _ h => h.elim
    (fun a => cancel_factor p.incidence.rays nx a xy) (fun b => p.cancel_right nx b yx)⟩
  intro hy
  obtain rfl := p.pin hy
  exact p.unit ((p.incidence.rays.single xy (p.times_zero_right rx)).symm ▸ p.origin)

end Spine

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

/-! ## TempFront -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation AreaLaw
open NativeIncidencePlane (Origin Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z : X}
open Growth

theorem live_right (p : Spine Q e f o) (mul : Times Q e f x y z)
    (nz : ¬ Origin Q z) : ¬ Origin Q y := by
  intro eq
  obtain rfl := p.pin eq
  exact nz (p.incidence.rays.single (p.times_zero_right (product_axes mul).1) mul ▸ p.origin)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature

/-! ## NativePencilOrbitStep -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
open NativeIncidencePlane (Radial Grid Plus)
open AreaLaw
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g k z o a s u v : X}
variable {h : X}
variable {M : X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem Spine.predecessor (m : Slide Q f M) (u : M o e) (v : M a o) :
    Radial Q e a ∧ IntrinsicSum Q a e o := by
  obtain ⟨k,ck⟩ := p.corner
  obtain ⟨nk,s,_⟩ := p.diagonal ck
  obtain ⟨z,h⟩ := m.onto f
  have ra := (p.low a).mpr (flip (m.along v))
  have grid : Grid Q e f a e z := ⟨ra,.inl rfl,(m.compare p.unit v h).mpr p.high,
    k,k,ck,.inl rfl,ck.1,link (m.along h) ck.2⟩
  have g : Plus Q e f a e o :=
    ⟨zero_axis p.origin,z,k,grid,ck,flip ((m.compare nk u h).mpr s)⟩
  exact ⟨ra,((p.incidence.projective_plus p.moves _ _ _).mpr g).2.2.2⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
open Seed

/-! ## NativePencilOrbitTorsion -/
section
open NativeIncidencePlane (Origin Opposite)
variable {X : Type} {Q M : X → X → Prop} {e f o x y z a b c : X}
variable (p : Spine Q e f o)
include p

theorem parallel_pull (m : Generation.Parallel Q M) (fix : M o o)
    (xa : M x a) (yb : M y b) (zc : M z c) (s : IntrinsicSum Q a b c) :
    IntrinsicSum Q x y z := by
  obtain ⟨T,h,t⟩ := s
  let R := fun u v w => ∃ j k l, M u j ∧ M v k ∧ M w l ∧ T j k l
  refine ⟨R,⟨?_,?_,?_⟩,a,b,c,xa,yb,zc,t⟩
  · intro u v
    obtain ⟨j,mj⟩ := m.total u
    obtain ⟨k,mk⟩ := m.total v
    obtain ⟨l,out⟩ := h.total j k
    obtain ⟨_,ml⟩ := m.onto l
    exact ⟨_,j,k,l,mj,mk,ml,out⟩
  · intro u hu v
    obtain rfl := p.pin hu
    obtain ⟨j,mj⟩ := m.total v
    exact ⟨⟨_,j,j,fix,mj,mj,(h.zero hu j).1⟩,⟨j,_,j,mj,fix,mj,(h.zero hu j).2⟩⟩
  · rintro k _ _ _ _ _ _ nk dx dy ⟨_,_,_,u,v,w,g⟩ ⟨_,_,_,u',v',w',g'⟩
    exact (m.compare nk w w').mpr
      (h.compatible nk ((m.compare nk u u').mp dx) ((m.compare nk v v').mp dy) g g')

theorem no_double_zero (hne : ¬ Opposite Q e f e e) (h : Opposite Q e f z z) : Origin Q z := by
  intro t hit
  obtain ⟨a,ha,sum⟩ := h
  obtain rfl := p.pin ha
  obtain ⟨rz,_,ro,g⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr sum
  obtain ⟨_,_,m,ho,fix,mz⟩ := p.scale z rz (fun hz => hz t hit)
  obtain rfl := p.pin ho
  exact hne ⟨_,ha,(p.incidence.projective_plus p.moves _ _ _).mp
    ⟨.inl rfl,.inl rfl,ro,p.parallel_pull m fix mz mz fix g⟩⟩

end

/-! ## NativePencilOrbitDiagonalSum -/
section
open NativeIncidencePlane (Origin Same Corner Opposite)
variable {X : Type} {Q : X → X → Prop} {e f o k z : X}
variable (p : Spine Q e f o)
include p

theorem own_probe (nk : ¬ Origin Q k) : ¬ Same Q k o k := by
  intro h
  obtain ⟨_,a,g,ka,ra⟩ := p.orbits.transitive k
  have na := fun hz => nk ((g.origin ka).mpr hz)
  have silent := (p.change ra na _ _).mp (g.same ka (p.bridge_pin g) ka h)
  exact na ((p.silent ra silent).symm ▸ p.origin)

theorem not_two : ¬ Opposite Q e f e e := by
  rintro ⟨u,hu,add⟩
  obtain rfl := p.pin hu
  obtain ⟨_,_,_,_,s,ee⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr add
  obtain ⟨k,ef⟩ := s.total e f
  have ck : Corner Q e f k :=
    ⟨s.compatible p.unit ident p.high (s.zero p.origin e).2 ef,
     s.compatible p.upright ((p.low _).mp (.inl rfl)) ident (s.zero p.origin f).1 ef⟩
  obtain ⟨nk,same,_⟩ := p.diagonal ck
  exact p.own_probe nk (s.compatible nk ident same ee ef)

theorem double_zero (h : Opposite Q e f z z) : Origin Q z :=
  p.no_double_zero p.not_two h

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine

/-! ## NativePencilOrbitGroup -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation
open NativeIncidencePlane (Plus Times Inverse)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x y z a b c d u v w : X}

namespace Spine
variable (p : Spine Q e f o)
include p

theorem associate (xy : Times Q e f x y a) (yz : Times Q e f y z b)
    (xb : Times Q e f x b d) : Times Q e f a z d := by
  obtain ⟨rx,ry⟩ := product_axes xy
  have rz := (product_axes yz).2
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    obtain rfl := p.incidence.rays.single xy (p.times_zero_left ry)
    obtain rfl := p.incidence.rays.single xb (p.times_zero_left (product_axis yz))
    exact p.times_zero_left rz
  rcases p.split ry with hy|ny
  · obtain rfl := p.pin hy
    obtain rfl := p.incidence.rays.single xy (p.times_zero_right rx)
    obtain rfl := p.incidence.rays.single yz (p.times_zero_left rz)
    obtain rfl := p.incidence.rays.single xb (p.times_zero_right rx)
    exact p.times_zero_left rz
  obtain ⟨_,_,m,hm,mo,mx⟩ := p.scale x rx nx
  obtain rfl := p.pin hm
  obtain ⟨_,_,n,hn,no,ne⟩ := p.scale y ry ny
  obtain rfl := p.pin hn
  have my := p.parallel_at m mo mx xy
  have mb := p.parallel_at m mo mx xb
  exact p.parallel_product (parallel_join n (parallel_reverse m)) ⟨_,no,mo⟩
    ⟨y,ne,my⟩ rz ⟨b,p.parallel_at n no ne yz,mb⟩

theorem mul_assoc (xy : Times Q e f x y a) (yz : Times Q e f y z b)
    (az : Times Q e f a z c) (xb : Times Q e f x b d) : c=d :=
  p.incidence.rays.single az (p.associate xy yz xb)

theorem left_dist (s : Plus Q e f a b c) (xa : Times Q e f x a u)
    (xb : Times Q e f x b v) (xc : Times Q e f x c w) : Plus Q e f u v w := by
  obtain ⟨ra,rb,rc,sum⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr s
  have rx := (product_axes xa).1
  refine (p.incidence.projective_plus p.moves _ _ _).mp
    ⟨product_axis xa,product_axis xb,product_axis xc,?_⟩
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    obtain rfl := p.incidence.rays.single xa (p.times_zero_left ra)
    obtain rfl := p.incidence.rays.single xb (p.times_zero_left rb)
    obtain rfl := p.incidence.rays.single xc (p.times_zero_left rc)
    obtain ⟨_,t⟩ := p.moves.shifts
    exact ⟨_,t.toProbeSum,(t.zero p.origin _).1⟩
  obtain ⟨_,_,m,hm,mo,mx⟩ := p.scale x rx nx
  obtain rfl := p.pin hm
  have ma := p.parallel_at m mo mx xa
  have mb := p.parallel_at m mo mx xb
  have mc := p.parallel_at m mo mx xc
  exact p.parallel_pull (parallel_reverse m) mo ma mb mc sum

theorem inverse_undo (inv : Inverse Q e f y x) (xz : Times Q e f x z b) :
    Times Q e f y b z := by
  obtain ⟨_,g⟩ := p.product (product_axes inv).1 (product_axis xz)
  exact (p.mul_assoc inv xz (p.unit_left (product_axes xz).2) g).symm ▸ g

end Spine

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeAntipodeCentral -/
section
open NativeIncidencePlane (Origin Radial Plus Times)
open AreaLaw
open PencilMoves (cancel_factor)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f x y z w o a b c s t u : X}

def NormsCentral (Q : X → X → Prop) (e f : X) :=
  ∀ {a b c u z}, Adjoint Q e f a c → Times Q e f a c u → Radial Q e b →
    Times Q e f u b z → Times Q e f b u z

def CommutesAt (Q : X → X → Prop) (e f u x : X) :=
  ∃ z, Times Q e f u x z ∧ Times Q e f x u z

variable (p : Spine Q e f o)
include p

theorem commute_reassociate (xy : Times Q e f x y a) (yz : Times Q e f y z b)
    (az : Times Q e f a z c) : Times Q e f x b c := by
  obtain ⟨_,xb⟩ := p.product (product_axes xy).1 (product_axis yz)
  exact (p.mul_assoc xy yz az xb).symm ▸ xb

theorem commute_remainder (s : Plus Q e f x y z)
    (a : CommutesAt Q e f u x) (b : CommutesAt Q e f u z) : CommutesAt Q e f u y := by
  obtain ⟨_,ux,xu⟩ := a
  obtain ⟨_,uz,zu⟩ := b
  have ru := (product_axes ux).1
  have ry := ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1
  obtain ⟨_,uy⟩ := p.product ru ry
  obtain ⟨_,yu⟩ := p.product ry ru
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin
    (p.left_dist s ux uy uz) (p.right_dist s xu yu zu)
  exact ⟨_,uy,eq.symm ▸ yu⟩

theorem commute_factor {d : X} (nt : ¬ Origin Q t) (td : Times Q e f t d w)
    (ct : CommutesAt Q e f u t) (cw : CommutesAt Q e f u w) : CommutesAt Q e f u d := by
  obtain ⟨_,ut,tu⟩ := ct
  obtain ⟨_,uw,wu⟩ := cw
  have ru := (product_axes ut).1
  have rd := (product_axes td).2
  obtain ⟨_,ud⟩ := p.product ru rd
  obtain ⟨_,du⟩ := p.product rd ru
  have eq := cancel_factor p.incidence.rays nt
    (commute_reassociate p tu ud (p.associate ut td uw)) (commute_reassociate p td du wu)
  exact ⟨_,ud,eq.symm ▸ du⟩

end

/-! ## NativeAntipodeDifference -/
section
open NativeIncidencePlane (Plus Times)
open AreaLaw
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f x o a b c s u v : X}
variable (p : Spine Q e f o)
include p

theorem add_chain (ab : Plus Q e f a b u) (bc : Plus Q e f b c v)
    (uc : Plus Q e f u c x) : Plus Q e f a v x := by
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    ((p.incidence.projective_plus p.moves _ _ _).mpr ab).1 bc.1
  exact (p.plus_assoc ab bc uc s).symm ▸ s

theorem mul_chain (ab : Times Q e f a b u) (bc : Times Q e f b c v)
    (uc : Times Q e f u c x) : Times Q e f a v x := by
  obtain ⟨_,s⟩ := p.product (product_axes ab).1 (product_axis bc)
  exact (p.mul_assoc ab bc uc s).symm ▸ s

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar

/-! ## NativePolarTransportCommute -/
section
open Generation
open NativeIncidencePlane (Times)
variable {X : Type} {Q : X → X → Prop} {e f o : X}

def Abelian (Q : X → X → Prop) (e f : X) :=
  ∀ {x y z}, Times Q e f x y z → Times Q e f y x z

def Central (Q : X → X → Prop) (e o : X) :=
  ∀ M N, Generation.Parallel Q M → Generation.Parallel Q N → M o o → N o o →
    ∀ a b u v, M e a → N e b → M b u → N a v → u=v

theorem central_iff (p : Spine Q e f o) : Central Q e o ↔ Abelian Q e f := by
  constructor
  · intro h x y z xy
    obtain ⟨rx,ry⟩ := product_axes xy
    rcases p.split rx with hx|nx
    · obtain rfl := p.pin hx
      obtain rfl := p.incidence.rays.single xy (p.times_zero_left ry)
      exact p.times_zero_right ry
    rcases p.split ry with hy|ny
    · obtain rfl := p.pin hy
      obtain rfl := p.incidence.rays.single xy (p.times_zero_right rx)
      exact p.times_zero_left rx
    obtain ⟨M,_,m,hm,mo,mx⟩ := p.scale x rx nx
    obtain rfl := p.pin hm
    obtain ⟨N,_,n,hn,no,ny'⟩ := p.scale y ry ny
    obtain rfl := p.pin hn
    obtain ⟨v,nv⟩ := n.total x
    have eq := h M N m n mo no x y z v mx ny' (p.parallel_at m mo mx xy) nv
    exact eq.symm ▸ p.parallel_product n no ny' rx nv
  · intro h M N m n mo no a b u v ma nb mu nv
    have ra := p.parallel_axis m mo (.inl rfl) ma
    have rb := p.parallel_axis n no (.inl rfl) nb
    exact p.incidence.rays.single (h (p.parallel_product m mo ma rb mu))
      (p.parallel_product n no nb ra nv)

end

/-! ## NativePolarTransportForm -/
section
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Plus AddPoint)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z b c d u v j : X}
variable (p : Spine Q e f o)
include p

theorem form_hit (h : Grid Q e f c d v) (rx : Radial Q e x) : Q x c ↔ Q x v :=
  ⟨fun q => p.symmetric ((h.2.2.1 _ rx).mp (p.symmetric q)),
   fun q => p.symmetric ((h.2.2.1 _ rx).mpr (p.symmetric q))⟩

theorem form_combine (g : Grid Q e f x y u) (nv : ¬ Origin Q v) (gb : Grid Q e f o y b)
    (same : Same Q v z b) (add : Plus Q e f x z j) : Q u v ↔ Q j v := by
  have m := Seed.moves p.incidence p.moves
  have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr add).2.1
  have xo := m.plus_zero g.1 p.origin
  have oy := m.commute p.origin (m.plus_zero gb.2.1 p.origin)
  have oo := m.plus_zero (zero_axis p.origin) p.origin
  have left : AddPoint Q e f x b u := ⟨_,_,_,_,_,_,p.row_zero g.1,gb,xo,oy,g⟩
  have right : AddPoint Q e f x z j :=
    ⟨_,_,_,_,_,_,p.row_zero g.1,p.row_zero rz,add,oo,p.row_zero add.1⟩
  exact (p.incidence.point_sum p.moves).compatible nv ident (flip same) left right v (.inl rfl)

end

/-! ## NativePolarTransportProject -/
section
open Seed Direction
open NativeIncidencePlane (Origin Radial Same)
variable {X : Type} {Q : X → X → Prop} {e f o k x u v : X}
variable (p : Spine Q e f o)
include p

theorem live_nonzero (live : ¬ Same Q e o k) : ¬ Origin Q k := by
  intro h
  obtain rfl := p.pin h
  exact live ident

theorem project_to_axis (live : ¬ Same Q e o k) (y : X) :
    ∃ z, Radial Q e z ∧ Same Q k z y := by
  have nk := live_nonzero p live
  obtain ⟨l,nl,s⟩ := p.perp k
  obtain ⟨_,d,ef,_,_⟩ := p.exchange
  obtain ⟨a,al⟩ := d.right l
  have na : ¬ Same Q e o a := by
    intro h
    have rl := (p.low l).mpr (d.same ef (p.bridge_pin d) al h)
    exact live ((p.change rl nl o k).mp s)
  obtain ⟨b,by'⟩ := d.right y
  obtain ⟨_,rt,tb⟩ := p.read b
  obtain ⟨_,r,tw⟩ := p.slice na rt
  obtain ⟨_,wu,_,ru⟩ := d.ray al r
  have uy := d.same ef wu by' (link (flip tw) tb)
  have ku := p.on_ray nk nl (p.reciprocal_probe nl nk s) ru
  obtain ⟨_,m,mo⟩ := p.origin_slide nk ku
  obtain ⟨_,mz⟩ := m.onto y
  exact ⟨_,(p.low _).mpr ((m.compare p.upright mo mz).mpr uy),m.along mz⟩

theorem project_unique (live : ¬ Same Q e o k) (ru : Radial Q e u) (rv : Radial Q e v)
    (uv : Same Q k u v) : u=v := by
  have diff : ¬ Aligned Q f k := fun h => live ((p.vertical k).mpr h)
  have flat := link (flip ((p.low u).mp ru)) ((p.low v).mp rv)
  exact p.axis rv (p.separates p.upright (live_nonzero p live) diff flat uv)

theorem adjoint_exists (rx : Radial Q e x) : ∃ z, Adjoint Q e f x z := by
  obtain ⟨_,g⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) rx
  obtain ⟨_,r,h⟩ := project_to_axis p (p.live_grid g (fun t => p.unit t.1)) f
  exact ⟨_,r,_,g,h⟩

theorem adjoint_unique (a : Adjoint Q e f x u) (b : Adjoint Q e f x v) : u=v := by
  obtain ⟨ru,k,gk,ku⟩ := a
  obtain ⟨rv,l,gl,lv⟩ := b
  have hk := p.live_grid gk (fun t => p.unit t.1)
  have hl := p.live_grid gl (fun t => p.unit t.1)
  have same := p.aligned_probe (live_nonzero p hk) (live_nonzero p hl)
    ⟨k,.inl rfl,p.labels gk gl⟩ v f
  exact project_unique p hk ru rv (link ku (flip (same.mpr lv)))

end

/-! ## NativePolarTransportResponse -/
section
open Seed Direction Generation
open NativeIncidenceDiagram (Area)
open AreaLaw
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o : X}

theorem unit_area (p : Spine Q e f o) : Area Q e f e f e := by
  have m := Seed.moves p.incidence p.moves
  exact ⟨_,_,_,_,_,_,p.row_zero (.inl rfl),p.incidence.mark p.origin,
    p.unit_left (.inl rfl),p.times_zero_left (zero_axis p.origin),
    m.commute p.origin (m.plus_zero (.inl rfl) p.origin)⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeRechartFactor -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g k x w o r t l : X}
variable (p : Spine Q e f o)
include p

theorem point_origin_split (x : X) : Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨_,_,g⟩ := p.cover x
  have t (h : Origin Q x) := p.incidence.coords p.moves g (p.row_zero (zero_axis p.origin))
    (fun w => ⟨fun k => (h _ k).elim,fun k => (p.origin _ k).elim⟩)
  rcases p.split g.1 with l|l
  · rcases p.split g.2.1 with r|r
    · obtain rfl := p.pin l
      obtain rfl := p.pin r
      exact .inl (fun w k => p.origin w ((p.labels g (p.row_zero (zero_axis p.origin)) w).mp k))
    exact .inr (fun h => r ((t h).2.symm ▸ p.origin))
  exact .inr (fun h => l ((t h).1.symm ▸ p.origin))

end

/-! ## NativeRechartMultiply -/
section
open NativeIncidencePlane (Times)
open AreaLaw
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f x y z o a b c u v : X}

theorem product_rectangle (p : Spine Q e f o) (comm : Abelian Q e f) {d : X}
    (ab : Times Q e f a b x) (cd : Times Q e f c d y)
    (ac : Times Q e f a c u) (bd : Times Q e f b d v)
    (uv : Times Q e f u v z) : Times Q e f x y z := by
  obtain ⟨_,bu⟩ := p.product (product_axes ab).2 (product_axis ac)
  have xc := p.associate (comm ab) ac bu
  have td := p.associate (comm bu) bd uv
  exact comm (p.associate (comm cd) (comm xc) (comm td))

end

/-! ## NativeShearScale -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g x y z w o a b r s t u v l : X}
variable {h : X}

theorem scale_full (p : Spine Q e f o) (ra : Radial Q e a) (x : X) :
    ∃ u, ProjectiveScale Q e a x u := by
  obtain ⟨_,d,t⟩ := p.moves.dilations a ra
  obtain ⟨u,w⟩ := d.total x
  exact ⟨u,ra,_,u,d,t,w,fun _ => Iff.rfl⟩

theorem sum_full (p : Spine Q e f o) (x y : X) : ∃ z, IntrinsicSum Q x y z := by
  obtain ⟨z,t⟩ := (p.incidence.point_sum p.moves).total x y
  exact ⟨z,(p.incidence.intrinsic_sum p.moves _ _ _).mp t⟩

theorem fixed_scale (p : Spine Q e f o) (nx : ¬ Origin Q x)
    (l : ProjectiveScale Q e a x u) (r : ProjectiveScale Q e b x u) : a=b := by
  obtain ⟨_,_,_,_,_,gx,ac,ad,gu⟩ := (p.incidence.projective_scale p.moves _ _ _).mp l
  obtain ⟨_,_,_,_,_,gx',bc,bd,gu'⟩ := (p.incidence.projective_scale p.moves _ _ _).mp r
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx gx' (fun _ => Iff.rfl)
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gu gu' (fun _ => Iff.rfl)
  rcases p.split gx.1 with hc|nc
  · rcases p.split gx.2.1 with hd|nd
    · obtain rfl := p.pin hc
      obtain rfl := p.pin hd
      have same := p.labels gx (p.row_zero (zero_axis p.origin))
      exact (nx (fun z hz => p.origin z ((same z).mp hz))).elim
    · exact p.cancel_right nd ad bd
  · exact p.cancel_right nc ac bc

theorem add_scaled (p : Spine Q e f o) (g : ProjectiveScale Q e a x v)
    (s : IntrinsicSum Q x v u) (h : Projective.plus Q e e a b) :
    ProjectiveScale Q e b x u := by
  obtain ⟨_,_,_,_,_,gx,ac,ad,gv⟩ := (p.incidence.projective_scale p.moves _ _ _).mp g
  obtain ⟨_,probe,add⟩ := s
  obtain ⟨_,_,gu⟩ := p.cover u
  obtain ⟨sc,sd⟩ := p.incidence.sum_coords p.moves probe gx gv gu add
  have plus := (p.incidence.projective_plus p.moves _ _ _).mp h
  obtain ⟨_,bc⟩ := p.product plus.1 gx.1
  obtain ⟨_,bd⟩ := p.product plus.1 gx.2.1
  obtain rfl := p.incidence.single p.moves (p.right_dist plus (p.unit_left gx.1) ac bc) sc
  obtain rfl := p.incidence.single p.moves (p.right_dist plus (p.unit_left gx.2.1) ad bd) sd
  exact (p.incidence.projective_scale p.moves _ _ _).mpr ⟨plus.1,_,_,_,_,gx,bc,bd,gu⟩

end

/-! ## NativeShearSound -/
section
open NativeIncidenceDiagram (Area)
open NativeIncidencePlane (Radial Grid Plus Times Difference)
open AreaLaw
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i j k x y z o a b c r s t u v l : X}
variable {n : X}
variable {d : X}

theorem scaled_axes (p : Spine Q e f o) (gx : Grid Q e f a b x)
    (sc : ProjectiveScale Q e k x u) :
    ∃ i j, Times Q e f k a i ∧ Times Q e f k b j ∧ Grid Q e f i j u := by
  obtain ⟨_,_,_,_,_,g,ka,kb,gu⟩ := (p.incidence.projective_scale p.moves _ _ _).mp sc
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx g (fun _ => Iff.rfl)
  exact ⟨_,_,ka,kb,gu⟩

theorem scaled_value (p : Spine Q e f o) (rz : Radial Q e z)
    (sc : ProjectiveScale Q e k z t) : Times Q e f k z t := by
  obtain ⟨_,_,kz,ko,gt⟩ := scaled_axes p (p.row_zero rz) sc
  obtain rfl := p.incidence.rays.single ko (p.times_zero_right sc.1)
  exact (p.incidence.strip _ _ _ p.origin gt).symm ▸ kz

theorem column_axes (p : Spine Q e f o) (gx : Grid Q e f a b x)
    (gy : Grid Q e f c d y) (col : AlongColumn Q e x y u) :
    ∃ k i j l n, Times Q e f k c i ∧ Times Q e f k d j ∧
      Plus Q e f a i l ∧ Plus Q e f b j n ∧ Grid Q e f l n u := by
  obtain ⟨_,_,sc,add⟩ := col
  obtain ⟨_,_,kc,kd,gw⟩ := scaled_axes p gy sc
  obtain ⟨_,_,_,_,_,_,g,g',ai,bj,gu⟩ :=
    (p.incidence.intrinsic_sum p.moves _ _ _).mpr add
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx g (fun _ => Iff.rfl)
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gw g' (fun _ => Iff.rfl)
  exact ⟨_,_,_,_,_,kc,kd,ai,bj,gu⟩

theorem common_difference (p : Spine Q e f o) (sub : Difference Q e f r s z)
    (rk : Plus Q e f r k u) (sk : Plus Q e f s k v) : Difference Q e f u v z := by
  have m := Seed.moves p.incidence p.moves
  have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr sub).2.1
  obtain ⟨_,vz⟩ := m.sum_exists p.origin sk.1 rz
  exact p.plus_assoc (m.commute p.origin sk) sub vz (m.commute p.origin rk) ▸ vz

theorem area_scale_first (p : Spine Q e f o) (ar : Area Q e f x y z)
    (sc : ProjectiveScale Q e k x u) (val : ProjectiveScale Q e k z t) :
    Area Q e f u y t := by
  obtain ⟨_,_,_,_,_,_,gx,gy,ad,bc,sub⟩ := ar
  obtain ⟨_,_,ka,kb,gu⟩ := scaled_axes p gx sc
  have kz := scaled_value p ((p.incidence.projective_plus p.moves _ _ _).mpr sub).2.1 val
  obtain ⟨_,kr⟩ := p.product sc.1 (product_axis ad)
  obtain ⟨_,ks⟩ := p.product sc.1 (product_axis bc)
  exact ⟨_,_,_,_,_,_,gu,gy,p.associate ka ad kr,p.associate kb bc ks,p.left_dist sub ks kz kr⟩

theorem area_scale_second (p : Spine Q e f o) (comm : Abelian Q e f)
    (ar : Area Q e f x y z) (sc : ProjectiveScale Q e k y v)
    (val : ProjectiveScale Q e k z t) : Area Q e f x v t := by
  obtain ⟨_,_,_,_,_,_,gx,gy,ad,bc,sub⟩ := ar
  obtain ⟨_,_,kc,kd,gv⟩ := scaled_axes p gy sc
  have kz := scaled_value p ((p.incidence.projective_plus p.moves _ _ _).mpr sub).2.1 val
  obtain ⟨_,kr⟩ := p.product sc.1 (product_axis ad)
  obtain ⟨_,ks⟩ := p.product sc.1 (product_axis bc)
  exact ⟨_,_,_,_,_,_,gx,gv,comm (p.associate kd (comm ad) kr),
    comm (p.associate kc (comm bc) ks),p.left_dist sub ks kz kr⟩

theorem area_shear_first (p : Spine Q e f o) (comm : Abelian Q e f)
    (ar : Area Q e f x y z) (col : AlongColumn Q e x y u) :
    Area Q e f u y z := by
  obtain ⟨_,_,_,_,_,_,gx,gy,ad,bc,sub⟩ := ar
  obtain ⟨_,_,_,_,_,kc,kd,ai,bj,gu⟩ := column_axes p gx gy col
  obtain ⟨_,cd⟩ := p.product gy.1 gy.2.1
  obtain ⟨_,mul⟩ := p.product (product_axes kc).1 (product_axis cd)
  obtain ⟨_,ld⟩ := p.product gu.1 gy.2.1
  obtain ⟨_,nc⟩ := p.product gu.2.1 gy.1
  exact ⟨_,_,_,_,_,_,gu,gy,ld,nc,common_difference p sub
    (p.right_dist ai ad (p.associate kc cd mul) ld)
    (p.right_dist bj bc (p.associate kd (comm cd) mul) nc)⟩

theorem area_shear_second (p : Spine Q e f o) (comm : Abelian Q e f)
    (ar : Area Q e f x y z) (col : AlongColumn Q e y x v) :
    Area Q e f x v z := by
  obtain ⟨_,_,_,_,_,_,gx,gy,ad,bc,sub⟩ := ar
  obtain ⟨_,_,_,_,_,ka,kb,ci,dj,gv⟩ := column_axes p gy gx col
  obtain ⟨_,ab⟩ := p.product gx.1 gx.2.1
  obtain ⟨_,mul⟩ := p.product (product_axes ka).1 (product_axis ab)
  obtain ⟨_,an⟩ := p.product gx.1 gv.2.1
  obtain ⟨_,bl⟩ := p.product gx.2.1 gv.1
  exact ⟨_,_,_,_,_,_,gx,gv,an,bl,common_difference p sub
    (p.left_dist dj ad (comm (p.associate kb (comm ab) mul)) an)
    (p.left_dist ci bc (comm (p.associate ka ab mul)) bl)⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## ReturnProjectivityComponents -/
section
open NativeIncidencePlane (Origin)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a c h k l x w u v t : X}
open Temperature
variable {s : X}

theorem pj_zero (p : Spine Q e f o) (ho : Origin Q a) (s : ProjectiveScale Q e a x u) :
    u=o := by
  obtain rfl := p.pin ho
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,h,k,gu⟩ := scaled_axes p gx s
  obtain rfl := p.incidence.rays.single h (p.times_zero_left gx.1)
  obtain rfl := p.incidence.rays.single k (p.times_zero_left gx.2.1)
  exact p.pin (fun w t => p.origin w ((p.labels gu (p.row_zero (zero_axis p.origin)) w).mp t))

theorem pj_direction (s : ProjectiveScale Q e a x u) : Aligned Q x u := by
  obtain ⟨_,_,w,l,_,xw,wu⟩ := s
  exact ⟨w,l.ray xw,wu⟩

theorem pj_same (p : Spine Q e f o) (r : ProjectiveScale Q e c x u)
    (t : ProjectiveScale Q e c x v) : SameRow Q u v := by
  obtain ⟨_,_,gh⟩ := p.cover x
  obtain ⟨_,_,f₁,f₂,gr⟩ := scaled_axes p gh r
  obtain ⟨_,_,g₁,g₂,gt⟩ := scaled_axes p gh t
  obtain rfl := p.incidence.rays.single f₁ g₁
  obtain rfl := p.incidence.rays.single f₂ g₂
  exact p.labels gr gt

end

/-! ## ReturnExposureDeflect -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o a d h x u v : X}
open Temperature
variable {D : X → X → Prop}

/-- Apply one motion, allowing any name for its output row. -/
def ev_apply (Q D : X → X → Prop) (x u : X) :=
  ∃ v, D x v ∧ SameRow Q v u

theorem ev_scale_iff (p : Spine Q e f o) (d : Dilation Q D) (de : D e a) :
    ev_apply Q D x u ↔ ProjectiveScale Q e a x u := by
  constructor
  · rintro ⟨_,dv,row⟩
    exact ⟨d.ray de,_,_,d,de,dv,row⟩
  intro h
  obtain ⟨v,dv⟩ := d.total x
  exact ⟨v,dv,pj_same p ⟨d.ray de,_,_,d,de,dv,fun _ => Iff.rfl⟩ h⟩

end

/-! ## ReturnProjectivityLinear -/
section
open NativeIncidencePlane (Grid Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c h x y z : X}
open Temperature
variable {g : X}

theorem pj_grid (p : Spine Q e f o) (g : Grid Q e f a b x) (row : SameRow Q x y) :
    Grid Q e f a b y := by
  obtain ⟨_,_,h⟩ := p.cover y
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves g h row
  exact h

theorem pj_compose (p : Spine Q e f o) (xy : ProjectiveScale Q e a x y)
    (yz : ProjectiveScale Q e b y z) (ba : Times Q e f b a c) :
    ProjectiveScale Q e c x z := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,ai,aj,gy⟩ := scaled_axes p gx xy
  obtain ⟨_,_,bk,bl,gz⟩ := scaled_axes p gy yz
  exact (p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨product_axis ba,_,_,_,_,gx,p.associate ba ai bk,p.associate ba aj bl,gz⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeShearPadded -/
section
open AreaLaw
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g o a u : X}

theorem padded_scale (p : Spine Q e f o) (g : ProjectiveScale Q e a o u) : u=o :=
  p.incidence.rays.single (scaled_value p (zero_axis p.origin) g) (p.times_zero_right g.1)

end

/-! ## NativeShearReverse -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f g z o t : X}

theorem reverse_at (p : Spine Q e f o) :
    ((Origin Q t ∧ Origin Q z) ∨ ProjectiveScale Q e t z e ∧ Radial Q e z) ↔
      NativeIncidencePlane.Reciprocal Q e f t z := by
  refine or_congr Iff.rfl ⟨fun g => scaled_value p g.2 g.1,?_⟩
  intro inv
  obtain ⟨rt,rz⟩ := product_axes inv
  exact ⟨(p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨rt,_,_,_,_,p.row_zero rz,inv,p.times_zero_right rt,p.row_zero (.inl rfl)⟩,rz⟩

end

/-! ## NativeShearUndo -/
section
open NativeIncidencePlane (Origin Radial Plus)
open AreaLaw
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f k x y w o a b c r t u l : X}
variable {n : X}

theorem undo_scale (p : Spine Q e f o) (sa : ProjectiveScale Q e a x u)
    (na : ¬ Origin Q a) : ∃ b, Radial Q e b ∧ ¬ Origin Q b ∧ ProjectiveScale Q e b u x := by
  obtain ⟨_,rb,nb,_,inv,_⟩ := p.two_sided_inverse sa.1 na
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,m,n,gu⟩ := scaled_axes p gx sa
  exact ⟨_,rb,nb,(p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨rb,_,_,_,_,gu,p.inverse_undo inv m,p.inverse_undo inv n,gx⟩⟩

theorem undo_sum (p : Spine Q e f o) (add : Plus Q e f a b c) (neg : Plus Q e f b k o) :
    Plus Q e f c k a := by
  have m := Seed.moves p.incidence p.moves
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr add).1
  have rk := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  have ao := m.plus_zero ra p.origin
  exact p.plus_medial add (m.commute p.origin (m.plus_zero rk p.origin)) ao neg ao

theorem column_reverse (p : Spine Q e f o) (h : AlongColumn Q e x y u) :
    AlongColumn Q e u y x := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,_,_,_,_,ka,kb,ax,by',gu⟩ := column_axes p gx gy h
  obtain ⟨t,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (product_axes ka).1 (zero_axis p.origin)
  have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  obtain ⟨w,sc⟩ := scale_full p rt y
  obtain ⟨_,_,ta,tb,gw⟩ := scaled_axes p gy sc
  have l := p.right_dist neg ka ta (p.times_zero_left gy.1)
  have r := p.right_dist neg kb tb (p.times_zero_left gy.2.1)
  exact ⟨t,w,sc,(p.incidence.intrinsic_sum p.moves u w x).mp
    ⟨_,_,_,_,_,_,gu,gw,undo_sum p ax l,undo_sum p by' r,gx⟩⟩

end

/-! ## NativeHomogeneousBalance -/
section
open NativeIncidencePlane (Radial Grid Plus Times)
open AreaLaw
open PencilMoves (zero_axis)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f k x y z w o a b c r s u v l d n : X}
variable {S : X → X → Prop}

theorem balance_along (p : Spine Q e f o)
    (gx : Grid Q e f a b x) (gy : Grid Q e f c d y) (gu : Grid Q e f u v z)
    (kc : Times Q e f k c r) (kd : Times Q e f k d s)
    (ar : Plus Q e f a r u) (bs : Plus Q e f b s v) : AlongColumn Q e x y z := by
  obtain ⟨w,gw⟩ := p.incidence.make p.moves (product_axis kc) (product_axis kd)
  exact ⟨k,w,(p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨(product_axes kc).1,_,_,_,_,gy,kc,kd,gw⟩,
    (p.incidence.intrinsic_sum p.moves _ _ _).mp ⟨_,_,_,_,_,_,gx,gw,ar,bs,gu⟩⟩

theorem balance_turn (p : Spine Q e f o)
    (ka : Times Q e f k a c) (ld : Times Q e f l b d)
    (kl : Times Q e f k l e) (lk : Times Q e f l k e)
    (gx : Grid Q e f a o x) (gy : Grid Q e f o b y)
    (gu : Grid Q e f c o u) (gv : Grid Q e f o n v)
    (neg : Plus Q e f d n o) (h : ShearTest Q e S) : S x y ↔ S v u := by
  have ops := Seed.moves p.incidence p.moves
  have rk := (product_axes ka).1
  have ko := p.times_zero_right rk
  obtain ⟨w,gw⟩ := p.incidence.make p.moves gu.1 gy.2.1
  obtain ⟨_,kn⟩ := p.product rk gv.2.1
  have first := balance_along p gy gx gw ka ko
    (ops.commute p.origin (ops.plus_zero gu.1 p.origin)) (ops.plus_zero gy.2.1 p.origin)
  have second := balance_along p gv gw gx (p.inverse_undo lk ka) ld
    (ops.commute p.origin (ops.plus_zero gx.1 p.origin)) (ops.commute p.origin neg)
  have third := balance_along p gw gv gu ko kn (ops.plus_zero gu.1 p.origin)
    (p.left_dist neg (p.inverse_undo kl ld) kn ko)
  exact ⟨fun s => h.right third (h.left (column_reverse p second) (h.right first s)),
    fun s => h.right (column_reverse p first) (h.left second (h.right (column_reverse p third) s))⟩

theorem panel_balance (p : Spine Q e f o) (ka : Times Q e f k a c)
    (ld : Times Q e f l b d) (kl : Times Q e f k l e) (lk : Times Q e f l k e) :
    PanelMove Q e f o a b c d := by
  have ops := Seed.moves p.incidence p.moves
  have ro := zero_axis (e:=e) p.origin
  have gx := p.row_zero (product_axes ka).2
  have gu := p.row_zero (product_axis ka)
  obtain ⟨_,gy⟩ := p.incidence.make p.moves ro (product_axes ld).2
  obtain ⟨_,gv⟩ := p.incidence.make p.moves ro (product_axis ld)
  obtain ⟨_,neg⟩ := ops.solve p.origin (product_axis ld) ro
  obtain ⟨_,gn⟩ := p.incidence.make p.moves ro
    ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  have ee := p.unit_left (show Radial Q e e from .inl rfl)
  refine ⟨_,_,_,_,gx,gy,gu,gv,fun _ h s => ?_⟩
  exact (balance_turn p (p.unit_left gu.1) (p.unit_left gv.2.1) ee ee gu gv gu gn neg h).mpr
    ((balance_turn p ka ld kl lk gx gy gu gn neg h).mp s)

end

/-! ## NativeSignedMeasuresBase -/
section
open NativeIncidencePlane (Origin)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f x y z o t : X}
variable {h : X}
variable (p : Spine Q e f o)
include p

theorem live_factors (h : Projective.times Q e x y z) (nz : ¬ Origin Q z) :
    (¬ Origin Q x) ∧ ¬ Origin Q y := by
  have t := (p.incidence.projective_times p.moves _ _ _).mp h
  obtain ⟨rx,ry⟩ := product_axes t
  constructor
  · intro zero
    obtain rfl := p.pin zero
    exact nz ((p.incidence.rays.single t (p.times_zero_left ry)).symm ▸ p.origin)
  intro zero
  obtain rfl := p.pin zero
  exact nz ((p.incidence.rays.single t (p.times_zero_right rx)).symm ▸ p.origin)

end

/-! ## NativeStateSymmetryAxial -/
section
open NativeIncidencePlane (Radial)
open AreaLaw
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f x y o a c r s t u v : X}
variable {n : X}
variable {M N : X → X → Prop}

theorem axial_central (p : Spine Q e f o) (c : Polar.Central Q e o)
    (ra : Radial Q e a) : Polar.Central Q a o := by
  intro M N m n mo no x y u v mx ny mu nv
  have comm : Abelian Q e f := (central_iff p).mp c
  obtain ⟨r,mr⟩ := m.total e
  obtain ⟨s,ns⟩ := n.total e
  have rx := p.parallel_product m mo mr ra mx
  have sy := p.parallel_product n no ns ra ny
  have ru := p.parallel_product m mo mr (product_axis sy) mu
  have sv := p.parallel_product n no ns (product_axis rx) nv
  obtain ⟨t,rs⟩ := p.product (product_axes rx).1 (product_axes sy).1
  exact p.incidence.rays.single (p.associate rs sy ru) (p.associate (comm rs) rx sv)

end

/-! ## NativeStateSymmetryCommute -/
section
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e f o : X}

def Commute (Q : X → X → Prop) :=
  ∀ o, Origin Q o → ∀ M N, Generation.Parallel Q M → Generation.Parallel Q N →
    M o o → N o o → ∀ x a b u v, M x a → N x b → M b u → N a v → SameRow Q u v

theorem commute_iff (p : Spine Q e f o) : Commute Q ↔ Polar.Central Q e o := by
  constructor
  · intro h M N m n mo no a b u v ma nb mu nv
    have rv := p.parallel_axis n no (p.parallel_axis m mo (.inl rfl) ma) nv
    exact p.axis rv (h o p.origin M N m n mo no e a b u v ma nb mu nv)
  · intro c t ht M N m n mo no x a b u v ma nb mu nv
    obtain rfl := p.pin ht
    obtain ⟨_,k,d,dx,rk⟩ := p.orbits.transitive x
    have pt := p.bridge_pin d
    obtain ⟨i,da⟩ := d.left a
    obtain ⟨j,db⟩ := d.left b
    obtain ⟨y,du⟩ := d.left u
    obtain ⟨z,dv⟩ := d.left v
    have eq := axial_central p c rk _ _ (transport_parallel d m) (transport_parallel d n)
      ⟨_,_,pt,mo,pt⟩ ⟨_,_,pt,no,pt⟩ i j y z
      ⟨x,a,dx,ma,da⟩ ⟨x,b,dx,nb,db⟩ ⟨b,u,db,mu,du⟩ ⟨a,v,da,nv,dv⟩
    exact d.flip.same_row (x:=z) (eq ▸ du) dv

theorem commute_abelian (p : Spine Q e f o) : Commute Q ↔ Abelian Q e f :=
  (commute_iff p).trans (central_iff p)

end

/-! ## NativeStateSymmetrySketchWeak -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f x y z o a b r s t : X}
variable {M : X → X → Prop}
variable (d : WeakSketch Q e f o)
include d

theorem WeakSketch.image (m : Generation.Parallel Q M) (mo : M o o) (mx : M x y)
    (rx : Radial Q e x) : Radial Q e y :=
  (d.low _).mpr ((m.compare d.upright mo mx).mp (d.bottom rx))

theorem WeakSketch.pencil (ra : Radial Q e a) (na : ¬ Origin Q a) (x : X) :
    Radial Q a x ↔ Radial Q e x := by
  obtain ⟨M,m,mo,ma,test⟩ := d.move a ra na
  obtain ⟨b,mx⟩ := m.onto x
  constructor
  · rintro (eq|away)
    · exact eq ▸ ra
    · exact d.image m mo mx (.inr ((test b x mx).mpr away))
  · intro rx
    have rb : Radial Q e b := d.image (parallel_reverse m) mo mx rx
    rcases rb with eq|away
    · subst b
      exact .inl (d.identify ra ((m.compare d.unit ma mx).mp ident) (d.bottom rx)).symm
    · exact .inr ((test b x mx).mp away)

theorem WeakSketch.orbit : PencilOrbit Q e o := by
  intro x
  obtain ⟨a,ra,s⟩ := d.read x
  rcases d.split ra with rfl|na
  · exact .inl s
  obtain ⟨_,m,mo,ma,_⟩ := d.move a ra na
  exact .inr ⟨_,_,m,mo,ma,s⟩

theorem WeakSketch.spine : Spine Q e f o :=
  (show LocalSpine Q e f o from ⟨d.origin,fun z => d.pin z,d.unit,d.low,d.pencil,
    d.reverse,d.exchange,d.orbits,d.slide,d.orbit⟩).spine

omit d in
theorem weak_pivot (p : Spine Q e f o) : WeakPivotMoves Q e o := by
  intro a ra na
  obtain ⟨M,m,mo,ma⟩ := p.normalize ra na
  refine ⟨M,m,mo,ma,?_⟩
  intro x y mx
  constructor
  · intro miss
    have ry := p.parallel_axis m mo (.inr miss) mx
    rcases (p.pencil ra na y).mpr ry with eq|away
    · subst y
      have same := (m.compare p.unit ma mx).mpr ident
      have ex := p.axis_unique (.inl rfl) (.inr miss) same
      exact (p.unit fun t hit => miss ⟨t,hit,ex ▸ hit⟩).elim
    · exact away
  · intro miss
    have ry := (p.pencil ra na y).mp (.inr miss)
    have rx : Radial Q e x := p.parallel_axis (parallel_reverse m) mo ry mx
    rcases rx with eq|away
    · subst x
      have same := (m.compare p.unit ma mx).mp ident
      have ay := p.axis_unique ra ry same
      exact (na fun t hit => miss ⟨t,hit,ay ▸ hit⟩).elim
    · exact away

omit d in
theorem weak_sketch_iff : WeakSketch Q e f o ↔ Spine Q e f o :=
  ⟨WeakSketch.spine,fun p => ⟨p.origin,p.unit,p.reverse,fun r => p.axis r,detects_spine p,
    p.exchange,p.orbits,p.axis_slide (.inl rfl),p.read,weak_pivot p⟩⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativeGenerationProbesCore -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
variable {X : Type} {Q D : X → X → Prop}
variable {x y u v : X}

def SameProbes (Q : X → X → Prop) (x y u v : X) :=
  ∀ D, Dilation Q D → (ProbeHit Q D x y ↔ ProbeHit Q D u v)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation

/-! ## ReturnProjectivityBase -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {x y u v : X}
open Temperature
variable {M N : X → X → Prop}

/-- Preserve all incidence readings obtained by dilating the second
    point. The two relations on names need only cover both slots. -/
def pj_pair (Q M N : X → X → Prop) :=
  Covers M ∧ Covers N ∧ ∀ {x y u v}, M x u → N y v → SameProbes Q x y u v

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativePairedActionsRelabel -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Direction Generation
open AreaLaw
variable {X : Type} {Q P : X → X → Prop}
variable {g i j x y z a b : X}
variable {h : X}
variable {D : X → X → Prop}

theorem probes_under (g : Equivalent Q P) (h : SameProbes Q x y a b) : SameProbes P x y a b := by
  intro D z
  have lift (i j : X) : ProbeHit Q D i j ↔ ProbeHit P D i j :=
    exists_congr fun _ => and_congr Iff.rfl (g _ _)
  exact (lift x y).symm.trans ((h D ((g.dilation _).mpr z)).trans (lift a b))

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired

/-! ## NativeShearFeedback -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e x y w a u v : X}

def Deflect (Q : X → X → Prop) (e x y w u : X) :=
  ∃ a v, SameProbes Q w y a e ∧ ProjectiveScale Q e a x v ∧ IntrinsicSum Q w v u

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction

/-! ## NativeGenerationProbes -/
section
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {x y u v z : X}

def PreservesProbes (Q : X → X → Prop) (K : X → X → X → Prop) :=
  ∀ x y u v, SameProbes Q x y u v → ∀ z, K x y z ↔ K u v z

end

/-! ## NativeGenerationTranspose -/
section
open NativeIncidencePlane (Origin Radial Opposite)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f u x y : X}

def Anchor (Q : X → X → Prop) (e : X) :=
  ∃ o v, Origin Q o ∧ Radial Q e v ∧ IntrinsicSum Q v e o ∧ Q v e

theorem identity_probe (x y : X) : ProbeHit Q Eq x y ↔ Q x y :=
  ⟨fun ⟨_,eq,h⟩ => eq.symm ▸ h,fun h => ⟨y,rfl,h⟩⟩

theorem identity_dilation (Q : X → X → Prop) : Dilation Q Eq := by
  refine ⟨fun x => ⟨x,rfl⟩,fun g => .inl g,?_⟩
  rintro _ _ _ _ _ _ h rfl rfl
  exact h

theorem anchor_edge (p : Seed.Incidence Q e f) (m : Movements Q e)
    (anc : Anchor Q e) (ru : Radial Q e u) : Q e u ↔ Opposite Q e f e u := by
  obtain ⟨o,v,ho,rv,add,hit⟩ := anc
  have j := moves p m
  have back := (p.projective_plus m _ _ _).mp ⟨rv,.inl rfl,zero_axis ho,add⟩
  have neg := j.commute ho back
  constructor
  · intro edge
    have eq := p.unique ho rv ru (p.chord hit ((p.reverse _ _ (.inl ru)).mp edge))
    exact ⟨o,ho,eq ▸ neg⟩
  · rintro ⟨_,hz,k⟩
    have eq := j.cancel ho neg (j.zero_unique hz ho ▸ k)
    exact (p.reverse _ _ (.inl ru)).mpr (eq ▸ hit)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation

/-! ## NativePolarTransportEvaluate -/
section
open NativeIncidencePlane (Origin Times Conjugate)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x z b c d t : X}

theorem adjoint_evaluate (p : Spine Q e f o) (h : Adjoint Q e f x z)
    (m : Times Q e f b z t) (u : Times Q e f c x d) : Q b d ↔ Q t c := by
  obtain ⟨rz,k,gk,s⟩ := h
  obtain ⟨l,j,gl,gj,r⟩ := u
  have frame : ShiftFrame Q e f := ⟨p.frame,p.moves.shifts⟩
  have nk := frame.column_nonzero gk.2.2.1
  have nj := frame.column_nonzero gj.2.2.1
  have sj := (p.aligned_probe nk nj ⟨k,.inl rfl,p.labels gk gj⟩ z f).mp s
  obtain ⟨D,a,ab⟩ := p.moves.dilations b (product_axes m).1
  obtain ⟨v,av⟩ := a.total f
  obtain ⟨_,at'⟩ := a.total z
  have atz : D z t := p.incidence.rays.single (p.incidence.product p.moves a ab rz at') m ▸ at'
  have hit := a.compatible nj sj atz av l r
  have vert := p.incidence.test p.moves p.origin gl (p.incidence.image p.origin a ab av)
  have rt := product_axis m
  have symm {a b : X} : Q a b ↔ Q b a := ⟨p.symmetric,p.symmetric⟩
  exact symm.trans (vert.symm.trans (symm.trans (hit.symm.trans
    (symm.trans ((gl.2.2.1 _ rt).symm.trans symm)))))

theorem adjoint_column (p : Spine Q e f o) (h : Adjoint Q e f x z)
    (m : Times Q e f b z t) (u : Times Q e f c x d) (_nc : ¬ Origin Q c) :
    Q b d ↔ Q t c :=
  adjoint_evaluate p h m u

theorem adjoint_conjugate (p : Spine Q e f o) (a : Anchor Q e) (h : Adjoint Q e f x z) :
    Conjugate Q e f x z := by
  obtain ⟨_,g,_⟩ := h.2
  have rx := g.2.1
  refine ⟨rx,h.1,?_⟩
  intro w rw
  constructor
  · intro hit
    obtain ⟨u,m⟩ := p.product rw h.1
    exact ⟨u,m,(anchor_edge p.incidence p.moves a (product_axis m)).mp
      (p.symmetric ((adjoint_column p h m (p.unit_left rx) p.unit).mp hit))⟩
  · rintro ⟨u,m,neg⟩
    exact (adjoint_column p h m (p.unit_left rx) p.unit).mpr
      (p.symmetric ((anchor_edge p.incidence p.moves a (product_axis m)).mpr neg))

end

/-! ## NativePolarTransportReciprocal -/
section
open NativeIncidencePlane (Origin Radial Times)
open AreaLaw
open PencilMoves (zero_axis)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g k x y z w o c r t u v : X}
variable {h : X}
variable (p : Spine Q e f o)
include p

omit p in
theorem Adjoint.radial (h : Adjoint Q e f x u) : Radial Q e x := by
  obtain ⟨_,g,_⟩ := h.2
  exact g.2.1

theorem Adjoint.at_unit (h : Adjoint Q e f x u) (m : Times Q e f t x v) :
    Q u t ↔ Q e v :=
  (adjoint_evaluate p h (p.unit_left h.1) m).symm

theorem adjoint_iff (rx : Radial Q e x) (ru : Radial Q e u) :
    Adjoint Q e f x u ↔ ∀ t v, Times Q e f t x v → (Q u t ↔ Q e v) := by
  refine ⟨fun h _ _ m => h.at_unit p m,?_⟩
  intro g
  obtain ⟨w,h⟩ := adjoint_exists p rx
  have eq : w=u := by
    apply p.axis_unique h.1 ru
    intro t rt
    obtain ⟨v,m⟩ := p.product rt rx
    exact (h.at_unit p m).trans (g t v m).symm
  exact eq ▸ h

theorem adjoint_unit : Adjoint Q e f e e := by
  obtain ⟨k,ck⟩ := p.corner
  exact ⟨.inl rfl,k,⟨.inl rfl,.inl rfl,ck.1,k,k,ck,.inl rfl,ck.1,ident⟩,(p.diagonal ck).2.1⟩

theorem adjoint_zero : Adjoint Q e f o o :=
  ⟨zero_axis p.origin,e,p.row_zero (.inl rfl),p.high⟩

theorem Adjoint.reverse (h : Adjoint Q e f x u) : Adjoint Q e f u x := by
  apply (adjoint_iff p h.1 h.radial).mpr
  intro t v m
  have g := adjoint_evaluate p h m (p.unit_left h.radial)
  exact ⟨fun k => p.symmetric (g.mp (p.symmetric k)),fun k => p.symmetric (g.mpr (p.symmetric k))⟩

theorem Adjoint.live (h : Adjoint Q e f x u) (nx : ¬ Origin Q x) : ¬ Origin Q u := by
  intro ho
  have r := h.reverse p
  rw [p.pin ho] at r
  exact nx ((adjoint_unique p r (adjoint_zero p)).symm ▸ p.origin)

theorem Adjoint.product (hx : Adjoint Q e f x u) (hy : Adjoint Q e f y v)
    (xy : Times Q e f x y z) (vu : Times Q e f v u w) : Adjoint Q e f z w := by
  apply (adjoint_iff p (product_axis xy) (product_axis vu)).mpr
  intro t c m
  obtain ⟨_,tx⟩ := p.product (product_axes m).1 hx.radial
  exact (adjoint_evaluate p hx vu tx).symm.trans (hy.at_unit p (p.associate tx xy m))

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar

/-! ## OrbitRotation -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation AreaLaw
open NativeIncidencePlane (Radial Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f b : X}
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
variable {k : X}

namespace OrbitTest

def UnitFactor (Q : X → X → Prop) (e f b : X) :=
  ∃ k, Adjoint Q e f b k ∧ Times Q e f b k e

theorem UnitFactor.radial (h : UnitFactor Q e f b) : Radial Q e b := by
  obtain ⟨_,adj,_⟩ := h
  exact adj.radial

end OrbitTest

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation

/-! ## NativePolarTransportEvaluateForm -/
section
open NativeIncidencePlane (Origin Grid Same Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}
variable (p : Spine Q e f o)
include p

theorem evaluate_column (h : Grid Q e f c d v) (nc : ¬ Origin Q c)
    (cz : Times Q e f c z d) (az : Adjoint Q e f z k) : Same Q v k f := by
  obtain ⟨l,j,gl,gj,r⟩ := cz
  obtain ⟨_,a,ga,same⟩ := az
  have nz := live_nonzero p (p.live_grid h (fun q => nc q.1))
  have na := live_nonzero p (p.live_grid ga (fun q => p.unit q.1))
  have nj := live_nonzero p (p.live_grid gj (fun q => p.unit q.1))
  have sj := (p.aligned_probe na nj ⟨a,.inl rfl,p.labels ga gj⟩ k f).mp same
  exact (p.aligned_probe nj nz ⟨l,r,p.labels gl h⟩ k f).mp sj

theorem evaluate_vertical (h : Grid Q e f c d v) (nc : ¬ Origin Q c)
    (cc : Adjoint Q e f c r) (dd : Adjoint Q e f d s) (n : Times Q e f y s t) :
    ∃ z b, Times Q e f z r t ∧ Grid Q e f o y b ∧ Same Q v z b := by
  obtain ⟨d',rd,cd,_⟩ := p.divide_left h.1 nc h.2.1
  obtain ⟨k,ak⟩ := adjoint_exists p rd
  obtain ⟨_,kr⟩ := p.product ak.1 cc.1
  obtain rfl := adjoint_unique p (cc.product p ak cd kr) dd
  have same := evaluate_column p h nc cd ak
  have nv := live_nonzero p (p.live_grid h (fun q => nc q.1))
  obtain ⟨_,m,me⟩ := p.moves.dilations y (product_axes n).1
  obtain ⟨z,mz⟩ := m.total k
  obtain ⟨b,mb⟩ := m.total f
  have yk := p.incidence.product p.moves m me ak.1 mz
  exact ⟨z,b,p.associate yk kr n,p.incidence.image p.origin m me mb,
    m.compatible nv same mz mb⟩

theorem evaluate_form (g : Grid Q e f x y u) (h : Grid Q e f c d v)
    (cc : Adjoint Q e f c r) (dd : Adjoint Q e f d s) (m : Times Q e f x r l)
    (n : Times Q e f y s t) (sum : Plus Q e f l t w) : Q u v ↔ Q e w := by
  have q := Seed.moves p.incidence p.moves
  have symm {a b : X} : Q a b ↔ Q b a := ⟨p.symmetric,p.symmetric⟩
  rcases p.split h.1 with hc|nc
  · obtain rfl := p.pin hc
    obtain rfl := adjoint_unique p cc (adjoint_zero p)
    obtain rfl := p.incidence.rays.single m (p.times_zero_right g.1)
    obtain rfl := p.incidence.single p.moves sum
      (q.commute p.origin (q.plus_zero (product_axis n) p.origin))
    exact (p.incidence.test p.moves p.origin g h).trans (symm.trans ((dd.reverse p).at_unit p n))
  have nv := live_nonzero p (p.live_grid h (fun t => nc t.1))
  obtain ⟨z,b,zr,gb,same⟩ := evaluate_vertical p h nc cc dd n
  obtain ⟨j,add⟩ := q.sum_exists p.origin g.1 (product_axes zr).1
  obtain ⟨_,jr⟩ := p.product add.1 cc.1
  obtain rfl := p.incidence.single p.moves (p.right_dist add m zr jr) sum
  exact (form_combine p g nv gb same add).trans ((form_hit p h add.1).symm.trans
    (symm.trans ((cc.reverse p).at_unit p jr)))

end

/-! ## NativePolarTransportAdd -/
section
open NativeIncidencePlane (Plus Opposite)
open AreaLaw
open NativeIncidencePlane (Inverse)
variable {X : Type} {Q : X → X → Prop}
variable {e f g j k x y z w o a b r s t u v l : X}
variable {h : X}
variable (p : Spine Q e f o)
include p

theorem Adjoint.add (hx : Adjoint Q e f x u) (hy : Adjoint Q e f y v)
    (xy : Plus Q e f x y z) (uv : Plus Q e f u v w) : Adjoint Q e f z w := by
  apply (adjoint_iff p xy.1 uv.1).mpr
  intro t k tk
  have rt := (product_axes tk).1
  obtain ⟨_,ht⟩ := adjoint_exists p rt
  obtain ⟨_,g⟩ := p.incidence.make p.moves hx.1 hy.1
  obtain ⟨_,j⟩ := p.incidence.make p.moves rt rt
  obtain ⟨_,tx⟩ := p.product rt hx.radial
  obtain ⟨_,ty⟩ := p.product rt hy.radial
  obtain ⟨_,us⟩ := p.product hx.1 ht.1
  obtain ⟨_,vs⟩ := p.product hy.1 ht.1
  obtain ⟨_,ws⟩ := p.product uv.1 ht.1
  have l := evaluate_form p g j ht ht us vs (p.right_dist uv us vs ws)
  have r := evaluate_form p j g (hx.reverse p) (hy.reverse p) tx ty (p.left_dist xy tx ty tk)
  have symm {a b : X} : Q a b ↔ Q b a := ⟨p.symmetric,p.symmetric⟩
  exact symm.trans (((ht.reverse p).at_unit p ws).trans (l.symm.trans (symm.trans r)))

theorem Adjoint.negative (h : Adjoint Q e f x u) (k : Adjoint Q e f y v)
    (neg : Opposite Q e f x y) : Opposite Q e f u v := by
  obtain ⟨_,g,s⟩ := neg
  obtain ⟨_,t⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin h.1 k.1
  have z := adjoint_unique p (h.add p k (p.pin g ▸ s) t) (adjoint_zero p)
  exact ⟨_,p.origin,z ▸ t⟩

theorem Adjoint.inverse (h : Adjoint Q e f x u) (k : Adjoint Q e f y v)
    (inv : Inverse Q e f x y) : Inverse Q e f v u := by
  obtain ⟨_,m⟩ := p.product k.1 h.1
  exact adjoint_unique p (h.product p k inv m) (adjoint_unit p) ▸ m

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## ReturnUnitBracket -/
section
open NativeIncidencePlane (Plus Times)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d i j x y z u v t : X}
open OrbitTest
open Temperature

/-- For a self-adjoint a and skew i the sum ai + ia is skew.
Commuting this sum with i cancels the middle term and gives
(ai)i = i(ia). No commutativity for an arbitrary product is used. -/
theorem uc_slide (p : Spine Q e f o)
    (sk : ∀ {x a y b}, Adjoint Q e f x a → Plus Q e f x a o →
      Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f x y)
    (aa : Adjoint Q e f a a) (ij : Adjoint Q e f i j) (z : Plus Q e f i j o)
    (ai : Times Q e f a i u) (ia : Times Q e f i a v) (ui : Times Q e f u i t) :
    Times Q e f i v t := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨b,ja⟩ := p.product ij.1 aa.1
  obtain ⟨c,aj⟩ := p.product aa.1 ij.1
  have vb := p.right_dist z ia ja (p.times_zero_left aa.1)
  have uc := p.left_dist z ai aj (p.times_zero_right aa.1)
  obtain ⟨s,uv⟩ := ops.sum_exists p.origin (product_axis ai) (product_axis ia)
  obtain ⟨d,bc⟩ := ops.sum_exists p.origin (product_axis ja) (product_axis aj)
  have sd := (aa.product p ij ai ja).add p (ij.product p aa ia aj) uv bc
  have neg := p.plus_medial uv (ops.commute p.origin bc) uc vb
    (ops.plus_zero (zero_axis p.origin) p.origin)
  obtain ⟨_,is',si⟩ := sk ij z sd neg
  obtain ⟨_,iu⟩ := p.product ij.radial (product_axis ai)
  obtain ⟨_,iv⟩ := p.product ij.radial (product_axis ia)
  have vi := p.associate ia ai iu
  exact ops.cancel p.origin (p.left_dist uv iu iv is')
    (ops.commute p.origin (p.right_dist uv ui vi si)) ▸ iv

/-- The commutator t = ai − ia is self-adjoint and satisfies
ti + it = 0. The difference is expressed using j = −i. -/
theorem uc_bracket (p : Spine Q e f o)
    (sk : ∀ {x a y b}, Adjoint Q e f x a → Plus Q e f x a o →
      Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f x y)
    (aa : Adjoint Q e f a a) (ij : Adjoint Q e f i j) (z : Plus Q e f i j o)
    (ai : Times Q e f a i u) (ia : Times Q e f i a v) :
    ∃ t, Adjoint Q e f t t ∧ Plus Q e f v t u ∧
      ∀ x y, Times Q e f t i x → Times Q e f i t y → Plus Q e f x y o := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨b,ja⟩ := p.product ij.1 aa.1
  have vb := p.right_dist z ia ja (p.times_zero_left aa.1)
  have ub := aa.product p ij ai ja
  obtain ⟨t,s⟩ := ops.sum_exists p.origin ub.radial ub.1
  have adj := ub.add p (ub.reverse p) s (ops.commute p.origin s)
  have vt := add_chain p vb (ops.commute p.origin s)
    (ops.commute p.origin (ops.plus_zero ub.radial p.origin))
  refine ⟨t,adj,vt,?_⟩
  intro x y ti it
  obtain ⟨_,ui⟩ := p.product ub.radial ij.radial
  have iv := uc_slide p sk aa ij z ai ia ui
  obtain ⟨_,iu⟩ := p.product ij.radial ub.radial
  have vi := p.associate ia ai iu
  have s1 := p.right_dist vt vi ti ui
  have s2 := p.left_dist vt iv it iu
  obtain ⟨_,xy⟩ := ops.sum_exists p.origin (product_axis ti) (product_axis it)
  exact ops.cancel p.origin (add_chain p s1 xy s2)
    (ops.plus_zero (product_axis iu) p.origin) ▸ xy

end

/-! ## ReturnUnitRoot -/
section
open NativeIncidencePlane (Origin Plus Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b d i j k x y z t : X}
open OrbitTest
open Temperature
variable {r : X}

/-- Suppose t is self-adjoint, anticommutes with a nonzero skew i,
and t = r². The skew difference k = r − r* commutes with t.
Then kt is skew as well. If k is live, cancellation forces i to
commute with t. If k vanishes the root is self-adjoint. -/
theorem uc_root_cases (p : Spine Q e f o)
    (sk : ∀ {x a y b}, Adjoint Q e f x a → Plus Q e f x a o →
      Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f x y)
    (ij : Adjoint Q e f i j) (z : Plus Q e f i j o) (ni : ¬ Origin Q i)
    (tt : Adjoint Q e f t t)
    (anti : ∀ x y, Times Q e f t i x → Times Q e f i t y → Plus Q e f x y o)
    (rr : Times Q e f r r t) : Adjoint Q e f r r ∨ t=o := by
  have ops := Seed.moves p.incidence p.moves
  have rt := (product_axes rr).1
  obtain ⟨b,rb⟩ := adjoint_exists p rt
  obtain ⟨_,bb⟩ := p.product rb.1 rb.1
  have bb : Times Q e f b b t := adjoint_unique p (rb.product p rb rr bb) tt ▸ bb
  obtain ⟨_,tr⟩ := p.product rt tt.1
  obtain ⟨_,tb⟩ := p.product rb.1 tt.1
  have cr : CommutesAt Q e f t r := ⟨_,p.associate rr rr tr,tr⟩
  have cb : CommutesAt Q e f t b := ⟨_,p.associate bb bb tb,tb⟩
  obtain ⟨k,bk⟩ := ops.solve p.origin rb.1 rt
  have rk := ((p.incidence.projective_plus p.moves _ _ _).mpr bk).2.1
  rcases p.split rk with zero|nk
  · obtain rfl := p.pin zero
    have eq := ops.single p.origin (ops.plus_zero rb.1 p.origin) bk
    exact .inl (eq ▸ rb)
  obtain ⟨d,kd⟩ := adjoint_exists p rk
  obtain ⟨_,rd⟩ := ops.sum_exists p.origin rt kd.1
  obtain rfl := adjoint_unique p rb ((rb.reverse p).add p kd bk rd)
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin rk kd.1
  have kz := ops.cancel p.origin (add_chain p bk sum rd) (ops.plus_zero rb.1 p.origin)
  have zero : Plus Q e f k d o := kz ▸ sum
  obtain ⟨_,tk,kt⟩ := commute_remainder p bk cb cr
  obtain ⟨_,td⟩ := p.product tt.1 kd.1
  have neg := p.left_dist zero tk td (p.times_zero_right tt.1)
  have ic := sk ij z (kd.product p tt kt td) neg
  obtain ⟨_,it,ti⟩ := commute_factor p nk kt (sk ij z kd zero) ic
  have gone := p.pin (p.double_zero ⟨_,p.origin,anti _ _ ti it⟩)
  exact .inr (p.cancel_right ni (gone ▸ ti) (p.times_zero_left ij.radial))

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeAxialSelectionCayley -/
section
open NativeIncidencePlane (Origin Radial Plus Times)
open AreaLaw
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i j x y z o a b c r s t u l : X}

theorem cayley_sum (p : Spine Q e f o) (s : Plus Q e f x y z)
    (l : CommutesAt Q e f t x) (r : CommutesAt Q e f t y) : CommutesAt Q e f t z := by
  obtain ⟨_,tx,xt⟩ := l
  obtain ⟨_,ty,yt⟩ := r
  have rt := (product_axes tx).1
  obtain ⟨_,tz⟩ := p.product rt s.1
  obtain ⟨_,zt⟩ := p.product s.1 rt
  have eq := p.incidence.single p.moves (p.left_dist s tx ty tz) (p.right_dist s xt yt zt)
  exact ⟨_,tz,eq.symm ▸ zt⟩

theorem cayley_mate (p : Spine Q e f o) (aStar : Adjoint Q e f a b)
    (na : ¬ Origin Q a) (nb : ¬ Origin Q b) (ab : CommutesAt Q e f a b)
    (ac : Times Q e f a c b) : Times Q e f c a b ∧ ∃ j, Adjoint Q e f c j ∧ Times Q e f c j e := by
  obtain ⟨_,aa⟩ := p.product aStar.radial aStar.radial
  obtain ⟨_,r,ca⟩ := commute_factor p na ac ⟨_,aa,aa⟩ ab
  obtain rfl := p.incidence.rays.single r ac
  have rc := (product_axes ac).2
  obtain ⟨j,cj⟩ := adjoint_exists p rc
  obtain ⟨_,jb⟩ := p.product cj.1 aStar.1
  obtain rfl := adjoint_unique p (aStar.product p cj ac jb) (aStar.reverse p)
  obtain ⟨_,unit⟩ := p.product rc cj.1
  have ok := p.associate unit jb ca
  exact ⟨ca,j,cj,p.cancel_right nb ok (p.unit_left aStar.1) ▸ unit⟩

theorem skew_commute (p : Spine Q e f o) (rt : Radial Q e t)
    (h : ∀ {i j}, Adjoint Q e f i j → Times Q e f i j e → CommutesAt Q e f t i)
    (ax : Adjoint Q e f x y) (xy : Plus Q e f x y o) : CommutesAt Q e f t x := by
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨a,ex⟩ := ops.sum_exists p.origin re ax.radial
  obtain ⟨b,ey⟩ := ops.sum_exists p.origin re ax.1
  obtain ⟨d,two⟩ := ops.sum_exists p.origin re re
  have sum := p.plus_medial ex ey two xy (ops.plus_zero two.1 p.origin)
  have nd : ¬ Origin Q d := fun hd => p.not_two ⟨d,hd,two⟩
  have adj := (adjoint_unit p).add p ax ex ey
  have live {a b : X} (s : Plus Q e f a b d) (u : Adjoint Q e f a b) : ¬ Origin Q a := by
    intro hz
    obtain rfl := p.pin hz
    obtain rfl := adjoint_unique p u (adjoint_zero p)
    exact nd ((ops.single p.origin (ops.plus_zero (zero_axis p.origin) p.origin) s) ▸ p.origin)
  have na := live sum adj
  have nb := live (ops.commute p.origin sum) (adj.reverse p)
  have one {u : X} (ru : Radial Q e u) : CommutesAt Q e f u e :=
    ⟨_,p.unit_right ru,p.unit_left ru⟩
  obtain ⟨_,aa⟩ := p.product ex.1 ex.1
  have ab := commute_remainder p sum ⟨_,aa,aa⟩ (cayley_sum p two (one ex.1) (one ex.1))
  obtain ⟨_,rc,ac,_⟩ := p.divide_left ex.1 na ey.1
  obtain ⟨ca,_,cj,unit⟩ := cayley_mate p adj na nb ab ac
  obtain ⟨_,ec⟩ := ops.sum_exists p.origin re rc
  obtain ⟨_,prod⟩ := p.product ec.1 ex.1
  obtain rfl := ops.single p.origin (p.right_dist ec (p.unit_left ex.1) ca prod) sum
  have ne := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr prod) nd).1
  exact commute_remainder p ex (one rt) (commute_factor p ne prod
    (cayley_sum p ec (one rt) (h cj unit)) (cayley_sum p two (one rt) (one rt)))

end

/-! ## NativeAxialSelectionSplit -/
section
open NativeIncidencePlane (Origin Radial Plus)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f x y z w o t : X}
variable (p : Spine Q e f o)
include p

theorem skew_sum (s : Plus Q e f x y z)
    (ax : CommutesAt Q e f t x) (ay : CommutesAt Q e f t y) : CommutesAt Q e f t z := by
  obtain ⟨_,tx,xt⟩ := ax
  obtain ⟨_,ty,yt⟩ := ay
  have rt := (product_axes tx).1
  obtain ⟨_,tz⟩ := p.product rt s.1
  obtain ⟨_,zt⟩ := p.product s.1 rt
  exact ⟨_,tz,p.incidence.single p.moves (p.right_dist s xt yt zt)
    (p.left_dist s tx ty tz) ▸ zt⟩

theorem skew_split (a : Adjoint Q e f x y) (s : Plus Q e f x y z)
    (double : Plus Q e f x x w) :
    ∃ b d, Adjoint Q e f b d ∧ Plus Q e f b d o ∧ Plus Q e f z b w := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨b,yb⟩ := ops.solve p.origin a.1 a.radial
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr yb).2.1
  obtain ⟨d,bd⟩ := adjoint_exists p rb
  obtain ⟨_,xd⟩ := ops.sum_exists p.origin a.radial bd.1
  obtain rfl := adjoint_unique p a ((a.reverse p).add p bd yb xd)
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin rb bd.1
  have b0 := ops.cancel p.origin (add_chain p yb sum xd) (ops.plus_zero a.1 p.origin)
  obtain ⟨_,zb⟩ := ops.sum_exists p.origin s.1 rb
  exact ⟨b,d,bd,b0 ▸ sum,p.plus_assoc s yb zb double ▸ zb⟩

theorem skew_halve (rt : Radial Q e t) (s : Plus Q e f x x z)
    (k : CommutesAt Q e f t z) : CommutesAt Q e f t x := by
  have ops := Seed.moves p.incidence p.moves
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr s).1
  obtain ⟨a,two⟩ := ops.sum_exists p.origin (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  have live : ¬ Origin Q a := fun h => p.not_two ⟨_,h,two⟩
  obtain ⟨_,ax⟩ := p.product two.1 rx
  have eq := ops.single p.origin (p.right_dist two (p.unit_left rx) (p.unit_left rx) ax) s
  have unit : CommutesAt Q e f t e := ⟨_,p.unit_right rt,p.unit_left rt⟩
  exact commute_factor p live (eq ▸ ax) (skew_sum p two unit unit) k

end

/-! ## NativeAxialSelectionTrace -/
section
open NativeIncidencePlane (Origin Radial Plus Times)
open AreaLaw
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i j k x y z w o a b c s t u v : X}

def ScalarCentre (Q : X → X → Prop) (e f a : X) :=
  ∀ {x z}, Times Q e f a x z → Times Q e f x a z

theorem ScalarCentre.at_point (p : Spine Q e f o) (h : ScalarCentre Q e f a)
    (ra : Radial Q e a) (rx : Radial Q e x) : CommutesAt Q e f x a := by
  obtain ⟨_,ax⟩ := p.product ra rx
  exact ⟨_,h ax,ax⟩

theorem centre_remainder (p : Spine Q e f o) (h : ScalarCentre Q e f a)
    (k : ScalarCentre Q e f c) (s : Plus Q e f a b c) : ScalarCentre Q e f b := by
  intro x z bx
  have rx := (product_axes bx).2
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr s).1
  obtain ⟨_,xb,bx'⟩ := commute_remainder p s (h.at_point p ra rx) (k.at_point p s.1 rx)
  exact p.incidence.rays.single bx' bx ▸ xb

theorem centre_sum (p : Spine Q e f o) (h : ScalarCentre Q e f a)
    (k : ScalarCentre Q e f b) (s : Plus Q e f a b c) : ScalarCentre Q e f c := by
  intro x z cx
  have rx := (product_axes cx).2
  obtain ⟨ra,rb,_⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr s
  obtain ⟨_,ax⟩ := p.product ra rx
  obtain ⟨_,bx⟩ := p.product rb rx
  obtain ⟨_,xc⟩ := p.product rx s.1
  exact p.incidence.single p.moves (p.left_dist s (h ax) (k bx) xc)
    (p.right_dist s ax bx cx) ▸ xc

theorem centre_product (p : Spine Q e f o) (h : ScalarCentre Q e f a)
    (k : ScalarCentre Q e f b) (t : Times Q e f a b c) : ScalarCentre Q e f c := by
  intro x z cx
  obtain ⟨_,bx⟩ := p.product (product_axes t).2 (product_axes cx).2
  obtain ⟨_,ax⟩ := p.product (product_axes t).1 (product_axes cx).2
  exact commute_reassociate p (h ax) t (p.associate ax (k bx)
    (commute_reassociate p t bx cx))

theorem centre_factor (p : Spine Q e f o) (na : ¬ Origin Q a)
    (h : ScalarCentre Q e f a) (k : ScalarCentre Q e f c)
    (t : Times Q e f a b c) : ScalarCentre Q e f b := by
  intro x z bx
  have rx := (product_axes bx).2
  obtain ⟨_,xb,bx'⟩ := commute_factor p na t (h.at_point p (product_axes t).1 rx)
    (k.at_point p (product_axis t) rx)
  exact p.incidence.rays.single bx' bx ▸ xb

theorem trace_centre (p : Spine Q e f o) (m : NormsCentral Q e f)
    (a : Adjoint Q e f x y) (s : Plus Q e f x y z) : ScalarCentre Q e f z := by
  have ops := Seed.moves p.incidence p.moves
  have ce : ScalarCentre Q e f e := by
    intro u v h
    have ru := (product_axes h).2
    exact p.incidence.rays.single (p.unit_left ru) h ▸ p.unit_right ru
  obtain ⟨_,xy⟩ := p.product a.radial a.1
  obtain ⟨_,en⟩ := ops.sum_exists p.origin (.inl rfl) (product_axis xy)
  obtain ⟨_,ex⟩ := ops.sum_exists p.origin (.inl rfl) a.radial
  obtain ⟨_,ey⟩ := ops.sum_exists p.origin (.inl rfl) a.1
  obtain ⟨_,w⟩ := p.product ex.1 a.1
  obtain ⟨_,h⟩ := p.product ex.1 ey.1
  have ny := ops.commute p.origin (p.right_dist ex (p.unit_left a.1) xy w)
  have t := p.plus_medial en s ex ny (p.left_dist ey (p.unit_right ex.1) w h)
  intro _ _ mul
  exact centre_remainder p (centre_sum p ce (fun g => m a xy (product_axes g).2 g) en)
    (fun g => m ((adjoint_unit p).add p a ex ey) h (product_axes g).2 g) t mul

theorem centre_abelian (p : Spine Q e f o) (m : NormsCentral Q e f)
    (a : Adjoint Q e f i j) (ne : i≠j) (u : ScalarCentre Q e f i) : Abelian Q e f := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,ij⟩ := ops.sum_exists p.origin a.radial a.1
  have v : ScalarCentre Q e f j := fun {_ _} h => centre_remainder p u (trace_centre p m a ij) ij h
  obtain ⟨d,jd⟩ := ops.solve p.origin a.1 a.radial
  have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr jd).2.1
  have nd : ¬ Origin Q d := by
    intro hd
    obtain rfl := p.pin hd
    exact ne (p.incidence.single p.moves jd (ops.plus_zero a.1 p.origin))
  have cd : ScalarCentre Q e f d := fun {_ _} h => centre_remainder p v u jd h
  intro x b z xb
  have rx := (product_axes xb).1
  obtain ⟨_,adj⟩ := adjoint_exists p rx
  obtain ⟨_,tr⟩ := ops.sum_exists p.origin rx adj.1
  obtain ⟨_,jx⟩ := p.product a.1 rx
  obtain ⟨_,jy⟩ := p.product a.1 adj.1
  obtain ⟨_,jt⟩ := p.product a.1 tr.1
  obtain ⟨_,dx⟩ := p.product rd rx
  obtain ⟨_,ix⟩ := p.product a.radial rx
  obtain ⟨_,total⟩ := ops.sum_exists p.origin (product_axis ix) (product_axis jy)
  have diff := p.plus_medial (p.left_dist tr jx jy jt) (ops.plus_zero (product_axis dx) p.origin)
    (p.right_dist jd jx dx ix) (ops.plus_zero (product_axis jy) p.origin) total
  exact centre_factor p nd cd
    (centre_remainder p (centre_product p v (trace_centre p m adj tr) jt)
      (trace_centre p m (a.product p adj ix (v jy)) total) diff) dx xb

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## ReturnResidualOpposite -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Plus)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b u v : X}
open OrbitTest
open Temperature

/-- The opposite of the unit commutes with every scalar. -/
theorem rs_minus (p : Spine Q e f o) (neg : Plus Q e f e a o) : ScalarCentre Q e f a := by
  intro b u ab
  obtain ⟨ra,rb⟩ := product_axes ab
  obtain ⟨v,ba⟩ := p.product rb ra
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin
    (p.right_dist neg (p.unit_left rb) ab (p.times_zero_left rb))
    (p.left_dist neg (p.unit_right rb) ba (p.times_zero_right rb))
  exact eq.symm ▸ ba

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

/-! ## NativeAxialSelectionBracket -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation
open NativeIncidencePlane (Plus)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f k x y z w o a b r s u v l : X}

def MixedCommute (Q : X → X → Prop) (e f o : X) :=
  ∀ {a x y}, Adjoint Q e f a a → Adjoint Q e f x y → Plus Q e f x y o → CommutesAt Q e f a x

theorem mixed_fixed (p : Spine Q e f o) (k : MixedCommute Q e f o)
    (hu : Adjoint Q e f u u) (hv : Adjoint Q e f v v) : CommutesAt Q e f u v := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨a,uv⟩ := p.product hu.1 hv.1
  obtain ⟨b,vu⟩ := p.product hv.1 hu.1
  have ab := hu.product p hv uv vu
  obtain ⟨_,s⟩ := ops.sum_exists p.origin ab.radial ab.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin ab.radial ab.radial
  obtain ⟨w,_,adj,zero,rest⟩ := skew_split p ab s double
  rcases p.split adj.radial with hw|nw
  · obtain rfl := p.pin hw
    have eq := ops.cancel p.origin (add_chain p s (ops.plus_zero ab.1 p.origin) rest) double
    exact ⟨a,uv,eq ▸ vu⟩
  obtain ⟨_,uw,wu⟩ := k hu adj zero
  obtain ⟨_,un⟩ := p.product hu.1 adj.1
  have skew := p.left_dist zero uw un (p.times_zero_right hu.1)
  have next := k hv (adj.product p hu wu un) skew
  obtain ⟨_,r,l⟩ := commute_factor p nw wu (k hv adj zero) next
  exact ⟨_,l,r⟩

theorem mixed_centre (p : Spine Q e f o) (k : MixedCommute Q e f o)
    (hu : Adjoint Q e f u u) : ScalarCentre Q e f u := by
  intro x z ux
  have ops := Seed.moves p.incidence p.moves
  have rx := (product_axes ux).2
  obtain ⟨_,a⟩ := adjoint_exists p rx
  obtain ⟨_,s⟩ := ops.sum_exists p.origin rx a.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin rx rx
  obtain ⟨_,_,bd,b0,zb⟩ := skew_split p a s double
  have fixed := mixed_fixed p k hu (a.add p (a.reverse p) s (ops.commute p.origin s))
  obtain ⟨_,ux',xu⟩ := skew_halve p hu.1 double (skew_sum p zb fixed (k hu bd b0))
  exact p.incidence.rays.single ux' ux ▸ xu

theorem mixed_norms (p : Spine Q e f o) (k : MixedCommute Q e f o) : NormsCentral Q e f :=
  fun adj sq _ m => mixed_centre p k (adj.product p (adj.reverse p) sq sq) m

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-! ## NativePolarTransportClean -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed
open NativeIncidencePlane (Origin Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x y u v r s z : X}

theorem first_zero (p : Spine Q e f o) (hx : Adjoint Q e f x u) (hy : Adjoint Q e f y v)
    (m : Times Q e f x u r) (n : Times Q e f y v s) (sum : Plus Q e f r s o) :
    Origin Q x := by
  intro b hit
  have nx : ¬ Origin Q x := fun h => h _ hit
  obtain ⟨k,gk⟩ := p.incidence.make p.moves hx.radial hy.radial
  have live := p.live_grid gk (fun h => nx h.1)
  apply p.own_probe (live_nonzero p live)
  intro t rt
  refine ⟨fun h => (p.origin _ h).elim,fun kt => ?_⟩
  obtain ⟨_,_,gt⟩ := p.cover t
  obtain ⟨l,rl,lx,_⟩ := p.divide_right hx.radial nx gt.1
  obtain ⟨_,d,dl⟩ := p.moves.dilations l rl
  obtain ⟨w,dw⟩ := d.total k
  obtain ⟨_,_,gw⟩ := p.cover w
  obtain ⟨lx',ly⟩ := p.incidence.products p.moves d dl dw gk gw
  obtain rfl := p.incidence.rays.single lx lx'
  have rows := p.slice_unique live (fun _ => Iff.rfl) rt (d.ray dw)
    (link (flip gt.2.2.1) gw.2.2.1)
  obtain ⟨_,lr⟩ := p.product rl (product_axis m)
  obtain ⟨_,ls⟩ := p.product rl (product_axis n)
  have eq := evaluate_form p gw gk hx hy (p.associate lx' m lr) (p.associate ly n ls)
    (p.left_dist sum lr ls (p.times_zero_right rl))
  exact (p.origin e (p.symmetric (eq.mp ((rows k).mp (p.symmetric kt))))).elim

theorem anisotropic (p : Spine Q e f o) (hx : Adjoint Q e f x u) (hy : Adjoint Q e f y v)
    (m : Times Q e f x u r) (n : Times Q e f y v s) (sum : Plus Q e f r s z)
    (zero : Origin Q z) : Origin Q x ∧ Origin Q y := by
  obtain rfl := p.pin zero
  have rev := (Seed.moves p.incidence p.moves).commute p.origin sum
  exact ⟨first_zero p hx hy m n sum,first_zero p hy hx n m rev⟩

theorem clean (p : Spine Q e f o) (a : Generation.Anchor Q e) (x : X) : ¬ Q x x := by
  intro hit
  obtain ⟨_,y,g,xy,ry⟩ := p.orbits.transitive x
  obtain ⟨_,hy⟩ := adjoint_exists p ry
  obtain ⟨_,n,_,hz,sum⟩ := ((adjoint_conjugate p a hy).2.2 _ ry).mp ((g.edge xy xy).mp hit)
  exact p.unit (anisotropic p (adjoint_unit p) hy (p.unit_left (.inl rfl)) n sum hz).1

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## ReturnSquareCayley -/
section
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d h i l x y z w u v t : X}
open OrbitTest
open Temperature

/-- The diagonal with coordinates (1,1) cannot be incident to itself. -/
theorem sq_three (p : Spine Q e f o) (anc : Anchor Q e)
    (two : Plus Q e f e e d) (three : Plus Q e f d e t) : ¬ Origin Q t := by
  have re : Radial Q e e := .inl rfl
  obtain ⟨u,g⟩ := p.incidence.make p.moves re re
  have form := evaluate_form p g g (adjoint_unit p) (adjoint_unit p)
    (p.unit_left re) (p.unit_left re) two
  intro z
  exact Polar.clean p anc u (form.mpr ((anchor_edge p.incidence p.moves anc two.1).mpr
    ⟨_,z,(Seed.moves p.incidence p.moves).commute p.origin three⟩))

/-- Factor the Cayley transform without assuming scalar commutation. -/
theorem sq_cayley (p : Spine Q e f o) (ax : Adjoint Q e f x y)
    (xy : Plus Q e f x y o) (ex : Plus Q e f e x a) (ey : Plus Q e f e y b) :
    ∃ c, UnitFactor Q e f c ∧ Times Q e f a c b ∧ Times Q e f c a b := by
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨d,two⟩ := ops.sum_exists p.origin re re
  have sum := p.plus_medial ex ey two xy (ops.plus_zero two.1 p.origin)
  have nd : ¬ Origin Q d := fun hd => p.not_two ⟨d,hd,two⟩
  have adj := (adjoint_unit p).add p ax ex ey
  have live {a b : X} (s : Plus Q e f a b d) (u : Adjoint Q e f a b) : ¬ Origin Q a := by
    intro hz
    obtain rfl := p.pin hz
    obtain rfl := adjoint_unique p u (adjoint_zero p)
    exact nd ((ops.single p.origin (ops.plus_zero (zero_axis p.origin) p.origin) s) ▸ p.origin)
  have na := live sum adj
  have nb := live (ops.commute p.origin sum) (adj.reverse p)
  have one : CommutesAt Q e f a e := ⟨_,p.unit_right ex.1,p.unit_left ex.1⟩
  obtain ⟨_,aa⟩ := p.product ex.1 ex.1
  have ab := commute_remainder p sum ⟨_,aa,aa⟩ (cayley_sum p two one one)
  obtain ⟨c,_,ac,_⟩ := p.divide_left ex.1 na ey.1
  obtain ⟨ca,unit⟩ := cayley_mate p adj na nb ab ac
  exact ⟨c,unit,ac,ca⟩

/-- The difference between the two squares (1+x)² and (1−x)² is 4x. -/
theorem sq_difference (p : Spine Q e f o)
    (xy : Plus Q e f x y o) (ex : Plus Q e f e x a) (ey : Plus Q e f e y b)
    (aa : Times Q e f a a u) (bb : Times Q e f b b v)
    (two : Plus Q e f e e d) (four : Plus Q e f d d t) (tx : Times Q e f t x w) :
    Plus Q e f v w u := by
  have ops := Seed.moves p.incidence p.moves
  have rx := (product_axes tx).2
  obtain ⟨_,dx⟩ := p.product two.1 rx
  have xx := p.right_dist two (p.unit_left rx) (p.unit_left rx) dx
  obtain ⟨_,dd⟩ := p.product two.1 two.1
  obtain rfl := ops.single p.origin (p.right_dist two (p.unit_left two.1) (p.unit_left two.1) dd) four
  have double := mul_chain p dd dx tx
  have yxx := add_chain p (ops.commute p.origin xy) xx (ops.commute p.origin (ops.plus_zero rx p.origin))
  have ba := ops.commute p.origin (add_chain p (ops.commute p.origin yxx)
    (ops.commute p.origin ey) (ops.commute p.origin ex))
  have ab := p.plus_medial ex ey two xy (ops.plus_zero two.1 p.origin)
  obtain ⟨_,ba'⟩ := p.product ey.1 ex.1
  obtain ⟨_,bd⟩ := p.product ey.1 (product_axis dx)
  obtain ⟨_,da⟩ := p.product (product_axis dx) ex.1
  have first := p.left_dist ba bb bd ba'
  have last := p.right_dist ba ba' da aa
  obtain ⟨_,xx'⟩ := p.product rx rx
  obtain ⟨_,gd,dg⟩ := cayley_sum p xx ⟨_,xx',xx'⟩ ⟨_,xx',xx'⟩
  obtain ⟨_,da',ad⟩ := cayley_sum p ex
    ⟨_,p.unit_right (product_axis dx),p.unit_left (product_axis dx)⟩ ⟨_,dg,gd⟩
  obtain rfl := p.incidence.rays.single da' da
  have split := p.right_dist (ops.commute p.origin ab) bd ad double
  exact add_chain p first split last

/-- Evaluate (x+x⁻¹+2)x as the first square. -/
theorem sq_sum (p : Spine Q e f o) (ex : Plus Q e f e x a)
    (ix : Times Q e f i x e) (xi : Plus Q e f x i h)
    (two : Plus Q e f e e d) (hd : Plus Q e f h d t)
    (aa : Times Q e f a a u) : Times Q e f t x u := by
  have ops := Seed.moves p.incidence p.moves
  have rx := (product_axes ix).2
  obtain ⟨_,dx⟩ := p.product two.1 rx
  obtain ⟨_,hx⟩ := p.product xi.1 rx
  obtain ⟨_,tx⟩ := p.product hd.1 rx
  obtain ⟨_,xx⟩ := p.product rx rx
  obtain ⟨_,ax⟩ := p.product ex.1 rx
  have sum := p.plus_medial (p.right_dist xi xx ix hx)
    (p.right_dist two (p.unit_left rx) (p.unit_left rx) dx)
    (p.right_dist (ops.commute p.origin ex) xx (p.unit_left rx) ax) ex
    (p.left_dist (ops.commute p.origin ex) ax (p.unit_right ex.1) aa)
  exact ops.single p.origin (p.right_dist hd hx dx tx) sum ▸ tx

/-- A Cayley square U=c² suffices to recover x+x⁻¹ by
(1−U)(x+x⁻¹+2)=4. All multiplication order is explicit. -/
theorem sq_decode (p : Spine Q e f o) (rt : Radial Q e t)
    (test : ∀ {c u}, UnitFactor Q e f c → Times Q e f c c u → CommutesAt Q e f t u)
    (ax : Adjoint Q e f x y) (xy : Plus Q e f x y o)
    (nx : ¬ Origin Q x) (ix : Times Q e f i x e)
    (xi : Plus Q e f x i h) : CommutesAt Q e f t h := by
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨a,ex⟩ := ops.sum_exists p.origin re ax.radial
  obtain ⟨b,ey⟩ := ops.sum_exists p.origin re ax.1
  obtain ⟨d,two⟩ := ops.sum_exists p.origin re re
  obtain ⟨l,four⟩ := ops.sum_exists p.origin two.1 two.1
  obtain ⟨s,hd⟩ := ops.sum_exists p.origin xi.1 two.1
  obtain ⟨c,unit,ac,ca⟩ := sq_cayley p ax xy ex ey
  obtain ⟨u,cc⟩ := p.product unit.radial unit.radial
  obtain ⟨_,aa⟩ := p.product ex.1 ex.1
  obtain ⟨_,bb⟩ := p.product ey.1 ey.1
  obtain ⟨_,lx⟩ := p.product four.1 ax.radial
  have diff := sq_difference p xy ex ey aa bb two four lx
  have sx := sq_sum p ex ix xi two hd aa
  obtain ⟨_,ba⟩ := p.product ey.1 ex.1
  have ab := mul_chain p ac ca ba
  have uaa := p.associate cc (mul_chain p ca aa ba) (mul_chain p ca ab bb)
  obtain ⟨v,uv⟩ := ops.solve p.origin (product_axis cc) re
  have rv := ((p.incidence.projective_plus p.moves _ _ _).mpr uv).2.1
  obtain ⟨_,vs⟩ := p.product rv hd.1
  obtain ⟨_,vx⟩ := p.product (product_axis vs) ax.radial
  have vl := ops.cancel p.origin (p.right_dist uv uaa (mul_chain p vs sx vx)
    (p.unit_left (product_axis aa))) diff
  have prod := p.cancel_right nx (vl ▸ vx) lx
  have live : ¬ Origin Q l := fun z => p.not_two ⟨_,p.double_zero ⟨_,z,four⟩,two⟩
  have nv := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr
    (prod ▸ vs : Times Q e f v s l)) live).1
  have one : CommutesAt Q e f t e := ⟨_,p.unit_right rt,p.unit_left rt⟩
  have ct := cayley_sum p two one one
  have cv := commute_remainder p uv (test unit cc) one
  exact commute_remainder p (ops.commute p.origin hd) ct
    (commute_factor p nv (prod ▸ vs : Times Q e f v s l) cv (cayley_sum p four ct ct))

end

/-! ## ReturnUnitAniso -/
section
open NativeIncidencePlane (Plus Times)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b h i j x y z u v t : X}
open OrbitTest
open Temperature

/-- Reverse both adjoints so the intrinsic grid argument applies directly
to the products x* x and y* y. No product order is interchanged. -/
theorem uc_aniso_pair (p : Spine Q e f o) {x a y b u v : X}
    (i : Adjoint Q e f x a) (j : Adjoint Q e f y b)
    (xu : Times Q e f a x u) (yv : Times Q e f b y v)
    (z : Plus Q e f u v o) : x=o ∧ y=o := by
  obtain ⟨ha,hb⟩ := Polar.anisotropic p (i.reverse p) (j.reverse p) xu yv z p.origin
  exact ⟨p.pin (fun t h => i.live p (fun hx => hx t h) ha),
    p.pin (fun t h => j.live p (fun hy => hy t h) hb)⟩

end

/-! ## ReturnUnitVanish -/
section
open NativeIncidencePlane (Origin Plus Times)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c i j x y z u v t : X}
open OrbitTest
open Temperature
variable {r : X}

/-- For a self-adjoint root r of t, the two terms of j(ti + it)
are exactly the norms of ri and ir. Here j = i* = −i.
Anisotropy now forces the root to vanish. -/
theorem uc_vanish (p : Spine Q e f o)
    (sk : ∀ {x a y b}, Adjoint Q e f x a → Plus Q e f x a o →
      Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f x y)
    (ij : Adjoint Q e f i j) (z : Plus Q e f i j o) (ni : ¬ Origin Q i)
    (adj : Adjoint Q e f r r)
    (anti : ∀ x y, Times Q e f t i x → Times Q e f i t y → Plus Q e f x y o)
    (rr : Times Q e f r r t) : t=o := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨u,ri⟩ := p.product adj.1 ij.radial
  obtain ⟨v,ir⟩ := p.product ij.radial adj.1
  obtain ⟨b,jr⟩ := p.product ij.1 adj.1
  obtain ⟨c,rj⟩ := p.product adj.1 ij.1
  have ub := adj.product p ij ri jr
  have vc := ij.product p adj ir rj
  obtain ⟨_,ui⟩ := p.product ub.radial ij.radial
  have iv := uc_slide p sk adj ij z ri ir ui
  obtain ⟨_,ci⟩ := p.product vc.1 ij.radial
  obtain ⟨_,jv⟩ := p.product ij.1 vc.radial
  have eq := ops.cancel p.origin
    (p.right_dist (p.left_dist z ri rj (p.times_zero_right adj.1))
      ui ci (p.times_zero_left ij.radial))
    (p.right_dist z iv jv (p.times_zero_left vc.radial))
  obtain ⟨_,ti⟩ := p.product (product_axis rr) ij.radial
  obtain ⟨_,it⟩ := p.product ij.radial (product_axis rr)
  obtain ⟨_,jx⟩ := p.product ij.1 (product_axis ti)
  obtain ⟨_,jy⟩ := p.product ij.1 (product_axis it)
  have bu := p.associate jr (mul_chain p rr ri ti) jx
  have vr := p.associate ir rr it
  have cr := p.associate jv vr jy
  have cv := mul_chain p (eq ▸ ci : Times Q e f c i _) ir cr
  have zero := p.left_dist (anti _ _ ti it) jx jy (p.times_zero_right ij.1)
  have gone := (uc_aniso_pair p ub vc bu cv zero).1
  obtain rfl := p.cancel_right ni (gone ▸ ri) (p.times_zero_left ij.radial)
  exact p.incidence.rays.single rr (p.times_zero_left (zero_axis p.origin))

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar

/-! ## NativePolarTransportPair -/
section
open Seed Direction Generation
open NativeIncidencePlane (Grid Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t k : X}
variable (p : Spine Q e f o)
include p

theorem pair_grid (g : Grid Q e f x y u) (h : Grid Q e f c d v)
    (cc : Adjoint Q e f c r) (dd : Adjoint Q e f d s) (m : Times Q e f x r l)
    (n : Times Q e f y s t) (sum : Plus Q e f l t w) : Projective.pairing Q e u v w := by
  refine ⟨sum.1,?_⟩
  rintro k z ⟨rk,_,b,D,de,dv,rows⟩
  obtain ⟨_,kk⟩ := adjoint_exists p rk
  obtain ⟨_,_,gb⟩ := p.cover b
  obtain ⟨kc,kd⟩ := p.incidence.products p.moves D de dv h gb
  obtain ⟨_,rk'⟩ := p.product cc.1 kk.1
  obtain ⟨_,sk'⟩ := p.product dd.1 kk.1
  obtain ⟨_,xrk⟩ := p.product g.1 (product_axis rk')
  obtain ⟨_,ysk⟩ := p.product g.2.1 (product_axis sk')
  obtain ⟨_,wk⟩ := p.product sum.1 kk.1
  have add := p.right_dist sum (p.associate m rk' xrk) (p.associate n sk' ysk) wk
  have test := evaluate_form p g gb (kk.product p cc kc rk') (kk.product p dd kd sk') xrk ysk add
  have symm {a b : X} : Q a b ↔ Q b a := ⟨p.symmetric,p.symmetric⟩
  exact symm.trans (((kk.reverse p).at_unit p wk).trans
    (test.symm.trans (symm.trans ((rows u).trans symm))))

theorem pair_unique (a : Projective.pairing Q e x y u) (b : Projective.pairing Q e x y v) :
    u=v := by
  apply p.axis_unique a.1 b.1
  intro t rt
  obtain ⟨_,d,dt⟩ := p.moves.dilations t rt
  obtain ⟨z,dz⟩ := d.total y
  have sc : ProjectiveScale Q e t y z := ⟨rt,_,z,d,dt,dz,fun _ => Iff.rfl⟩
  exact (a.2 _ _ sc).trans (b.2 _ _ sc).symm

theorem pair_value (x y : X) : AxisValue Q e (Projective.pairing Q e x y) := by
  obtain ⟨_,_,g⟩ := p.cover x
  obtain ⟨_,_,h⟩ := p.cover y
  obtain ⟨_,cc⟩ := adjoint_exists p h.1
  obtain ⟨_,dd⟩ := adjoint_exists p h.2.1
  obtain ⟨_,m⟩ := p.product g.1 cc.1
  obtain ⟨_,n⟩ := p.product g.2.1 dd.1
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis m) (product_axis n)
  have val := pair_grid p g h cc dd m n sum
  exact ⟨_,sum.1,val,fun _ q => pair_unique p q val⟩

theorem pair_hit (g : Projective.pairing Q e x y u) : Q x y ↔ Q e u :=
  (g.2 e y ⟨.inl rfl,Eq,y,identity_dilation Q,rfl,rfl,fun _ => Iff.rfl⟩).symm.trans
    ⟨p.symmetric,p.symmetric⟩

end

/-! ## NativePolarTransportGram -/
section
open Seed Generation AreaLaw
open NativeIncidenceDiagram (Area)
open NativeIncidencePlane (Grid Times Difference)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x y z a b c d u v r t l : X}
variable (p : Spine Q e f o)
include p

theorem pair_hermitian (xy : Projective.pairing Q e x y u) (yx : Projective.pairing Q e y x v) :
    Adjoint Q e f u v := by
  obtain ⟨_,_,g⟩ := p.cover x
  obtain ⟨_,_,j⟩ := p.cover y
  obtain ⟨_,ca⟩ := adjoint_exists p g.1
  obtain ⟨_,cb⟩ := adjoint_exists p g.2.1
  obtain ⟨_,cc⟩ := adjoint_exists p j.1
  obtain ⟨_,cd⟩ := adjoint_exists p j.2.1
  obtain ⟨_,m⟩ := p.product g.1 cc.1
  obtain ⟨_,n⟩ := p.product g.2.1 cd.1
  obtain ⟨_,m'⟩ := p.product j.1 ca.1
  obtain ⟨_,n'⟩ := p.product j.2.1 cb.1
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,h⟩ := ops.sum_exists p.origin (product_axis m) (product_axis n)
  obtain ⟨_,k⟩ := ops.sum_exists p.origin (product_axis m') (product_axis n')
  obtain rfl := pair_unique p xy (pair_grid p g j cc cd m n h)
  obtain rfl := pair_unique p yx (pair_grid p j g ca cb m' n' k)
  exact (ca.product p (cc.reverse p) m m').add p (cb.product p (cd.reverse p) n n') h k

theorem area_by_columns (gu : Grid Q e f a b u) (gv : Grid Q e f c d v)
    (left : Times Q e f a d r) (right : Times Q e f b c t) (z : X) :
    Area Q e f u v z ↔ Difference Q e f r t z := by
  refine ⟨?_,fun sub => ⟨_,_,_,_,_,_,gu,gv,left,right,sub⟩⟩
  rintro ⟨_,_,_,_,_,_,hu,hv,l,k,sub⟩
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gu hu (fun _ => Iff.rfl)
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gv hv (fun _ => Iff.rfl)
  obtain rfl := p.incidence.rays.single left l
  obtain rfl := p.incidence.rays.single right k
  exact sub

theorem area_product_iff (x y z : X) : AreaProduct Q e f x y z ↔ Times Q e f x y z := by
  have ops := Seed.moves p.incidence p.moves
  have zero := p.times_zero_left (zero_axis p.origin)
  constructor
  · rintro ⟨_,_,_,ho,gu,gv,ar⟩
    obtain rfl := p.pin ho
    obtain ⟨_,mul⟩ := p.product gu.1 gv.2.1
    have sub := (area_by_columns p gu gv mul zero z).mp ar
    exact ops.cancel p.origin (ops.commute p.origin (ops.plus_zero (product_axis mul) p.origin)) sub ▸ mul
  · intro mul
    obtain ⟨rx,ry⟩ := product_axes mul
    obtain ⟨_,gv⟩ := p.incidence.make p.moves (zero_axis p.origin) ry
    exact ⟨_,_,_,p.origin,p.row_zero rx,gv,(area_by_columns p (p.row_zero rx) gv mul zero z).mpr
      (ops.commute p.origin (ops.plus_zero (product_axis mul) p.origin))⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar

/-! ## NativePairedActionsPair -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Generation
open NativeIncidencePlane (Times)
open PencilMoves (product_axis)
variable {X : Type} {Q M N : X → X → Prop} {e f o x y a b u v t r z k : X}
variable (p : Spine Q e f o)
include p

theorem move_scale (m : Generation.Parallel Q M) (mo : M o o)
    (ma : M e a) (mx : M x u) : ProjectiveScale Q e a x u := by
  have h : ShiftFrame Q e f := ⟨p.frame,p.moves.shifts⟩
  have c : ColumnMap Q e f M := by
    refine ⟨m.total,⟨o,p.origin,mo⟩,?_⟩
    intro k _ _ _ _ col s l r
    have nk := col.elim (fun eq => eq.symm ▸ p.upright) h.column_nonzero
    exact (m.compare nk l r).mp s
  have ra := p.parallel_axis m mo (.inl rfl) ma
  obtain ⟨w,rw,s⟩ := h.radial_image p.sweep c mx
  exact ⟨ra,_,w,h.dilation p.sweep c,⟨ra,a,ma,fun _ => Iff.rfl⟩,
    ⟨rw,u,mx,s⟩,fun j => (s j).symm⟩

theorem pair_left (m : Generation.Parallel Q M) (mo : M o o) (ma : M e a) (mx : M x u)
    (g : Projective.pairing Q e x y t) (at' : Times Q e f a t r) :
    Projective.pairing Q e u y r := by
  obtain ⟨ra,_,_,_,_,gx,ac,ad,gu⟩ :=
    (p.incidence.projective_scale p.moves _ _ _).mp (move_scale p m mo ma mx)
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,j⟩ := adjoint_exists p gy.1
  obtain ⟨_,l⟩ := adjoint_exists p gy.2.1
  obtain ⟨_,cj⟩ := p.product gx.1 j.1
  obtain ⟨_,dl⟩ := p.product gx.2.1 l.1
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis cj) (product_axis dl)
  obtain rfl := pair_unique p (pair_grid p gx gy j l cj dl s) g
  obtain ⟨_,acj⟩ := p.product ra (product_axis cj)
  obtain ⟨_,adl⟩ := p.product ra (product_axis dl)
  exact pair_grid p gu gy j l (p.associate ac cj acj) (p.associate ad dl adl)
    (p.left_dist s acj adl at')

theorem pair_right (n : Generation.Parallel Q N) (no : N o o) (nb : N e b)
    (adj : Adjoint Q e f b k) (ny : N y v) (g : Projective.pairing Q e u y r)
    (rk : Times Q e f r k z) : Projective.pairing Q e u v z := by
  obtain ⟨_,rs,yu,_⟩ := pair_value p y u
  obtain ⟨_,bs⟩ := p.product adj.radial rs
  have vu := pair_left p n no nb ny yu bs
  have j := adj.product p (pair_hermitian p yu g) bs rk
  obtain ⟨_,_,uv,_⟩ := pair_value p u v
  exact adjoint_unique p (pair_hermitian p vu uv) j ▸ uv

theorem pair_move (m : Generation.Parallel Q M) (n : Generation.Parallel Q N)
    (mo : M o o) (no : N o o) (ma : M e a) (nb : N e b)
    (adj : Adjoint Q e f b k) (mx : M x u) (ny : N y v)
    (g : Projective.pairing Q e x y t) (at' : Times Q e f a t r)
    (rk : Times Q e f r k z) : Projective.pairing Q e u v z :=
  pair_right p n no nb adj ny (pair_left p m mo ma mx g at') rk

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired

/-! ## NativePolarTransportOperations -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Generation AreaLaw
open NativeIncidenceDiagram (Area)
open NativeIncidencePlane (Grid Plus)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x y z u v n : X}
variable (p : Spine Q e f o)
include p

theorem area_sum_columns (a : Anchor Q e) (gu : Grid Q e f x y u) (gv : Grid Q e f n e v)
    (hit : Q n e) (z : X) : Area Q e f u v z ↔ Plus Q e f x y z := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,ho,neg⟩ := (anchor_edge p.incidence p.moves a gv.1).mp (p.symmetric hit)
  obtain rfl := p.pin ho
  obtain ⟨_,yn⟩ := p.product gu.2.1 gv.1
  have opp := ops.commute p.origin
    (p.left_dist neg (p.unit_right gu.2.1) yn (p.times_zero_right gu.2.1))
  apply (area_by_columns p gu gv (p.unit_right gu.1) yn z).trans
  constructor
  · intro sub
    have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr sub).2.1
    exact p.plus_medial sub (ops.plus_zero gu.2.1 p.origin) opp (ops.plus_zero rz p.origin)
      (ops.commute p.origin (ops.plus_zero rz p.origin))
  · intro sum
    exact p.plus_medial (ops.commute p.origin (ops.plus_zero (product_axis yn) p.origin)) sum
      (ops.commute p.origin (ops.plus_zero gu.1 p.origin)) opp (ops.plus_zero gu.1 p.origin)

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar

/-! ## ReturnReflexFactor -/
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw
open NativeIncidencePlane (Origin Radial)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b k l x z t : X}
open NativeIncidenceDiagram (Area)
open OrbitTest
open Temperature
variable {n : X}

theorem rf_witness (p : Spine Q e f o) (anc : Anchor Q e) (nx : ¬ Origin Q x) :
    ∃ k z, Area Q e f x k z ∧ ¬ Origin Q z := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨a,b,gx⟩ := p.cover x
  rcases p.split gx.1 with oa|na
  · have eq := p.pin oa
    subst a
    obtain ⟨_,n,_,rn,_,hn⟩ := id anc
    obtain ⟨k,gk⟩ := p.incidence.make p.moves rn (show Radial Q e e from .inl rfl)
    refine ⟨k,b,(area_sum_columns p anc gx gk hn b).mpr
      (op.commute p.origin (op.plus_zero gx.2.1 p.origin)),?_⟩
    intro z
    have eq := p.pin z
    subst b
    exact nx (fun t l => p.origin t ((p.labels gx (p.row_zero (zero_axis p.origin)) t).mp l))
  exact ⟨f,a,⟨_,_,_,_,_,_,gx,p.incidence.mark p.origin,p.unit_right gx.1,
    p.times_zero_right gx.2.1,op.commute p.origin (op.plus_zero gx.1 p.origin)⟩,na⟩

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Direction Generation

/-! ## NativeProjectiveBalanceConnect -/
section
open NativeIncidencePlane (Grid)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x a b : X}
variable (p : Spine Q e f o)
include p

theorem slot_axes (g : Grid Q e f a b x) :
    Projective.pairing Q e x e a ∧ Projective.pairing Q e x f b := by
  have m := Seed.moves p.incidence p.moves
  exact ⟨pair_grid p g (p.row_zero (.inl rfl)) (adjoint_unit p) (adjoint_zero p)
      (p.unit_right g.1) (p.times_zero_right g.2.1) (m.plus_zero g.1 p.origin),
    pair_grid p g (p.incidence.mark p.origin) (adjoint_zero p) (adjoint_unit p)
      (p.times_zero_right g.1) (p.unit_right g.2.1)
      (m.commute p.origin (m.plus_zero g.2.1 p.origin))⟩

end

/-! ## NativeProjectiveBalanceSpread -/
section
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y j : X}
variable (p : Spine Q e f o)
include p

theorem origin_pair (y : X) : Projective.pairing Q e o y o :=
  ⟨zero_axis p.origin,fun _ _ _ => ⟨fun h => (p.origin _ h).elim,fun h => (p.origin _ h).elim⟩⟩

theorem pair_origin (x : X) : Projective.pairing Q e x o o := by
  obtain ⟨_,_,gx⟩ := p.cover x
  have j := adjoint_zero p
  exact pair_grid p gx (p.row_zero (zero_axis p.origin)) j j
    (p.times_zero_right gx.1) (p.times_zero_right gx.2.1)
    ((Seed.moves p.incidence p.moves).plus_zero (zero_axis p.origin) p.origin)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation

/-! ## NativeRechartRecover -/
section
open NativeIncidencePlane (Origin Radial)
open AreaLaw
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g x z o a c v : X}

theorem row_probe_value (p : Spine Q e f o) (nx : ¬ Origin Q x) (ra : Radial Q e a) :
    ∃ v, Projective.pairing Q e x v a := by
  obtain ⟨c,d,g⟩ := p.cover x
  have m := Seed.moves p.incidence p.moves
  have sum := m.plus_zero ra p.origin
  rcases p.split g.1 with hc|nc
  · have nd : ¬ Origin Q d := by
      intro hd
      obtain rfl := p.pin hc
      obtain rfl := p.pin hd
      have same := p.labels g (p.row_zero (zero_axis p.origin))
      exact nx (fun z hz => p.origin z ((same z).mp hz))
    obtain ⟨_,rt,dt,_⟩ := p.divide_left g.2.1 nd ra
    obtain ⟨_,adj⟩ := adjoint_exists p rt
    obtain ⟨_,v⟩ := p.incidence.make p.moves (zero_axis p.origin) adj.1
    exact ⟨_,pair_grid p g v (adjoint_zero p) (adj.reverse p) (p.times_zero_right g.1) dt
      (m.commute p.origin sum)⟩
  obtain ⟨_,rt,ct,_⟩ := p.divide_left g.1 nc ra
  obtain ⟨_,adj⟩ := adjoint_exists p rt
  exact ⟨_,pair_grid p g (p.row_zero adj.1) (adj.reverse p) (adjoint_zero p) ct
    (p.times_zero_right g.2.1) sum⟩

end

/-! ## NativeShearSeed -/
section
open NativeIncidenceDiagram (Area)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f j x y z w o r s l : X}
variable {d : X} (p : Spine Q e f o)
include p

theorem area_single (h : Area Q e f x y z) (j : Area Q e f x y w) : z=w := by
  obtain ⟨_,_,_,_,_,_,gx,gy,l,r,s⟩ := h
  exact (Seed.moves p.incidence p.moves).cancel p.origin s ((area_by_columns p gx gy l r w).mp j)

end

/-! ## NativeStateSymmetryInversion -/
section
open NativeIncidencePlane (Origin Plus)
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f x y z w o a b c t u v : X}
variable {n h : X}
variable {M N D : X → X → Prop}

def Turn (Q D : X → X → Prop) :=
  Generation.Parallel Q D ∧ (∃ o, Origin Q o ∧ D o o) ∧
  (∀ x y z, D x y → D y z → SameRow Q x z) ∧
  ¬ (∀ x y, D x y → SameRow Q x y)

def ContactUnit (Q : X → X → Prop) (a : X) :=
  ∃ D b, Turn Q D ∧ D a b ∧ Q a b

variable (p : Spine Q e f o)
include p

theorem parallel_rows (m : Generation.Parallel Q M) (n : Generation.Parallel Q N)
    (mo : M o o) (no : N o o) (ma : M e a) (na : N e a)
    (mx : M x u) (nx : N x v) : SameRow Q u v := by
  intro y
  obtain ⟨t,rt,h,_⟩ := pair_value p x y
  obtain ⟨_,prod⟩ := p.product (p.parallel_axis m mo (.inl rfl) ma) rt
  exact (pair_hit p (pair_left p m mo ma mx h prod)).trans
    (pair_hit p (pair_left p n no na nx h prod)).symm

theorem turn_value (t : Turn Q D) (da : D e a) : Plus Q e f e a o := by
  obtain ⟨d,⟨z,hz,dz⟩,sq,ne⟩ := t
  have doo : D o o := p.pin hz ▸ dz
  have ra := p.parallel_axis d doo (.inl rfl) da
  obtain ⟨w,dw⟩ := d.total a
  have we : w=e := p.axis (.inl rfl) (fun t => (sq e a w da dw t).symm)
  have aa := p.parallel_product d doo da ra dw
  subst w
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨b,add⟩ := ops.sum_exists p.origin (.inl rfl) ra
  obtain ⟨c,m⟩ := p.product ra add.1
  have eq := p.incidence.single p.moves (p.left_dist add (p.unit_right ra) aa m)
    (ops.commute p.origin add)
  subst c
  rcases p.split add.1 with h|n
  · exact p.pin h ▸ add
  have ae := p.cancel_right n m (p.unit_left add.1)
  have stay : Generation.Parallel Q Eq := by
    refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
    rintro _ _ _ _ _ _ rfl rfl
    exact Iff.rfl
  exact (ne (fun x _ h => parallel_rows p stay d rfl doo rfl (ae ▸ da) (x:=x) rfl h)).elim

end

/-! ## NativeStateSymmetryStart -/
section
open AreaLaw
variable {X : Type} {Q : X → X → Prop}
variable {e f o : X}

def Start (Q : X → X → Prop) (e f o : X) :=
  WeakSketch Q e f o ∧ Commute Q ∧ ContactUnit Q e

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation AreaLaw

/-! ## ReturnScalarPhase -/
section
variable {X : Type} {Q : X → X → Prop}
variable {e f o : X}
open OrbitTest
open Temperature
variable {s : X}

theorem cx_ab (s : Start Q e f o) : Abelian Q e f :=
  (commute_abelian s.1.spine).mp s.2.1

end

/-! ## ReturnIntersectionAxis -/
section
open NativeIncidencePlane (Radial Grid)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c i j k l x y z w u v t : X}
open OrbitTest
open Temperature
variable {s g : X}
variable {A B : X → X → X → X → Prop} {r q : X}
variable {U : X → Prop}

/-- The generated predicate is stable under the recovered adjoint.  This
    uses the universal closure induction directly, including every root. -/
theorem ix_adjoint (s : Start Q e f o) (u : idc_core Q e f o x) (j : Adjoint Q e f x y) :
    idc_core Q e f o y := by
  intro U v
  have p := s.1.spine
  have l := Seed.moves p.incidence p.moves
  let W := fun a => ∀ b, Adjoint Q e f a b → U b
  suffices w : gp_closed Q e f o W from u W w _ j
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a k
    exact adjoint_unique p (adjoint_unit p) k ▸ v.1
  · intro a b c A B t z k
    have r := (p.incidence.projective_plus p.moves _ _ _).mpr t
    obtain ⟨_,i⟩ := adjoint_exists p r.1
    obtain ⟨_,j'⟩ := adjoint_exists p r.2.1
    obtain ⟨_,q⟩ := l.sum_exists p.origin i.1 j'.1
    exact adjoint_unique p (i.add p j' t q) k ▸ v.2.1 (A _ i) (B _ j') q
  · intro a b A t z k
    obtain ⟨_,i⟩ := adjoint_exists p ((p.incidence.projective_plus p.moves _ _ _).mpr t).1
    obtain ⟨_,z',q⟩ := i.negative p k ⟨o,p.origin,t⟩
    exact v.2.2.1 (A _ i) (p.pin z' ▸ q)
  · intro a b c A B t z k
    obtain ⟨_,i⟩ := adjoint_exists p (product_axes t).1
    obtain ⟨_,j'⟩ := adjoint_exists p (product_axes t).2
    obtain ⟨_,q⟩ := p.product j'.1 i.1
    exact adjoint_unique p (i.product p j' t q) k ▸ v.2.2.2.1 (B _ j') (A _ i) q
  · intro a b A t z k
    obtain ⟨_,i⟩ := adjoint_exists p (product_axes t).1
    exact v.2.2.2.2.1 (A _ i) (cx_ab s (i.inverse p k t))
  · intro a b A t z k
    obtain ⟨_,q⟩ := p.product k.1 k.1
    exact v.2.2.2.2.2.1 (A _ (k.product p k t q)) q
  intro a b c A _ g z k
  obtain ⟨eq,_⟩ := p.incidence.coords p.moves g (p.incidence.axis p.origin k.radial) (fun _ => Iff.rfl)
  exact A _ (eq.symm ▸ k)

/-- Every grid description of a generated point has generated coordinates. -/
theorem ix_coords (s : Start Q e f o) (u : idc_core Q e f o x) (g : Grid Q e f a b x) :
    idc_core Q e f o a ∧ idc_core Q e f o b := by
  have p := s.1.spine
  have l := Seed.moves p.incidence p.moves
  have v := idc_closed Q e f o
  obtain ⟨_,neg⟩ := l.solve p.origin (.inl rfl) (zero_axis p.origin)
  have zero := v.2.1 v.1 (v.2.2.1 v.1 neg) neg
  let W := fun z => idc_core Q e f o z ∧ ∀ i j, Grid Q e f i j z →
    idc_core Q e f o i ∧ idc_core Q e f o j
  have scalar {z} (r : Radial Q e z) (c : idc_core Q e f o z) : W z := by
    refine ⟨c,?_⟩
    intro i j k
    obtain ⟨a',b'⟩ := p.incidence.coords p.moves k (p.incidence.axis p.origin r) (fun _ => Iff.rfl)
    exact ⟨a'.symm ▸ c,b'.symm ▸ zero⟩
  suffices w : gp_closed Q e f o W from (u W w).2 _ _ g
  refine ⟨scalar (.inl rfl) v.1,fun A B t => scalar t.1 (v.2.1 A.1 B.1 t),?_,
    fun A B t => scalar (product_axis t) (v.2.2.2.1 A.1 B.1 t),
    fun A t => scalar (product_axes t).2 (v.2.2.2.2.1 A.1 t),
    fun A t => scalar (product_axes t).1 (v.2.2.2.2.2.1 A.1 t),?_⟩
  · intro i j A t
    exact scalar ((p.incidence.projective_plus p.moves _ _ _).mpr t).2.1 (v.2.2.1 A.1 t)
  intro i j z A B t
  refine ⟨v.2.2.2.2.2.2 A.1 B.1 t,?_⟩
  intro k l w
  obtain ⟨a',b'⟩ := p.incidence.coords p.moves t w (fun _ => Iff.rfl)
  exact ⟨a' ▸ A.1,b' ▸ B.1⟩

end

/-! ## ReturnIntersectionOutput -/
section
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o a b c d j x y z u v : X}
open OrbitTest
open Temperature
variable {s g : X}
variable {r : X}

/-- Compute the pairing from the original grid readings inside the intersection. -/
theorem ix_pair (s : Start Q e f o) (u : idc_core Q e f o x)
    (v : idc_core Q e f o y) (r : Projective.pairing Q e x y z) : idc_core Q e f o z := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨a,b,g⟩ := p.cover x
  obtain ⟨c,d,j⟩ := p.cover y
  obtain ⟨ua,ub⟩ := ix_coords s u g
  obtain ⟨vc,vd⟩ := ix_coords s v j
  obtain ⟨_,ci⟩ := adjoint_exists p j.1
  obtain ⟨_,dh⟩ := adjoint_exists p j.2.1
  obtain ⟨_,ak⟩ := p.product g.1 ci.1
  obtain ⟨_,bl⟩ := p.product g.2.1 dh.1
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis ak) (product_axis bl)
  have eq := pair_unique p (pair_grid p g j ci dh ak bl sum) r
  exact eq ▸ cl.2.1 (cl.2.2.2.1 ua (ix_adjoint s vc ci) ak)
    (cl.2.2.2.1 ub (ix_adjoint s vd dh) bl) sum

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
