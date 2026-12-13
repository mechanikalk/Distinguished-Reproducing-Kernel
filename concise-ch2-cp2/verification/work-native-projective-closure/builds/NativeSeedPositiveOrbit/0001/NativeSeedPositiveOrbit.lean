import NativeSeedPositiveDiagonal

/-! Raw tests on the cubic table. For each point on the unit column,
matching three diagonal samples at one axial point is sufficient.
A label-preserving motion that moves the point onto the axis gives
the same match. No common choice of motions is required. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Conjugate Pairing Numeral)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c o u v : X}

open NativeIncidencePlane (Same)
variable {K : X → X → X → Prop}

def ColumnOrbits (K : X → X → X → Prop) :=
  ∃ o e, ConstantRow K o e ∧ ∀ x, Same (KernelEdges K) e e x →
    ∃ y S, Radial (KernelEdges K) e y ∧ TableAction K S ∧ S x y

def MatchingSamples (K : X → X → X → Prop) :=
  ∃ o e, ConstantRow K o e ∧ ∀ x, Same (KernelEdges K) e e x →
    ∃ y j k l, Radial (KernelEdges K) e y ∧
      Samples (KernelEdges K) K x x j k l ∧ Samples (KernelEdges K) K y y j k l

private theorem cube_unique (h : Three Q e f i) (g : CubicProbe Q e f x a)
    (k : CubicProbe Q e f x b) : a=b := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,sa,pa⟩ := g
  obtain ⟨_,sb,pb⟩ := k
  obtain rfl := p.single ho sa sb
  obtain ⟨_,_,_,unique⟩ := h.drawing_arithmetic.power _ 3 sa.1
  exact (unique _ pa).trans (unique _ pb).symm

private theorem fits_output (h : Three Q e f i)
    (g : Fits Q e f x a b c) (k : Fits Q e f x u v z) : a=u ∧ b=v ∧ c=z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,_,⟨_,ho,s⟩,t,ha,hb,hc⟩ := g
  obtain ⟨_,_,⟨_,hw,s'⟩,t',hu,hv,hz⟩ := k
  obtain rfl := p.zero_unique ho hw
  obtain rfl := p.cancel ho s s'
  obtain rfl := p.single ho t t'
  exact ⟨cube_unique h ha hu,cube_unique h hb hv,cube_unique h hc hz⟩

variable (g : RealizesKernel Q e f i K)
include g

theorem decoded_kernel : RealizesKernel (KernelEdges K) e f i K := by
  let d : Relabel Q (KernelEdges K) := ⟨id,fun h => h,fun x => ⟨x,rfl⟩,g.direct_edges⟩
  exact ⟨transfer_three g.1 g.direct_edges,fun x y z =>
    (g.2 _ _ _).trans (d.kernel e f true x y z)⟩

theorem orbit_samples (orbits : ColumnOrbits K) : MatchingSamples K := by
  obtain ⟨o,a,row,pos⟩ := orbits
  refine ⟨o,a,row,?_⟩
  intro x col
  obtain ⟨y,S,ry,act,xy⟩ := pos x col
  have h := decoded_kernel g
  obtain ⟨j,k,l,s⟩ := samples_exist h x x
  have d := h.correspondence act.total act.onto act.compares
  exact ⟨y,j,k,l,ry,s,d.samples act.compares xy xy s⟩

theorem samples_iff : MatchingSamples K ↔ ColumnDiagonals Q e := by
  let d : Relabel Q (KernelEdges K) := ⟨id,fun h => h,fun x => ⟨x,rfl⟩,g.direct_edges⟩
  have h := decoded_kernel g
  constructor
  · rintro ⟨o,a,row,pos⟩ x b col pair
    obtain ⟨_,eq⟩ := (g.constant o a).mp row
    subst a
    obtain ⟨y,j,k,l,ry,sx,sy⟩ := pos x ((d.same _ _ _).mp col)
    have px := (d.pairing _ _ _ _ _).mp ((projective_pairing g.1 _ _ _).mp pair)
    have py := (h.extract sy b).mp (h.fit sx px)
    exact ⟨y,(d.radial e y).mpr ry,
      (projective_pairing g.1 _ _ _).mpr ((d.pairing _ _ _ _ _).mpr py)⟩
  · intro col
    obtain ⟨_,p,r,pr,_⟩ := g.1.ground
    obtain ⟨o,ho⟩ := r.origin
    refine ⟨o,e,(g.constant _ _).mpr ⟨ho,rfl⟩,?_⟩
    intro x first
    obtain ⟨b,px⟩ := p.pairing_exists r pr x x
    obtain ⟨y,ry,py⟩ := col x b ((d.same e e x).mpr first)
      ((projective_pairing g.1 x x b).mpr px)
    obtain ⟨j,k,l,sx⟩ := samples_exist h x x
    obtain ⟨_,_,_,sy⟩ := samples_exist h y y
    have fx := h.fit sx ((d.pairing e f x x b).mp px)
    have fy := h.fit sy ((d.pairing e f y y b).mp ((projective_pairing g.1 _ _ _).mp py))
    obtain ⟨rfl,rfl,rfl⟩ := fits_output h.1 fx fy
    exact ⟨y,_,_,_,(d.radial e y).mp ry,sx,sy⟩

theorem orbit_complete (orbits : ColumnOrbits K) : Projective.CompleteReadings Q e :=
  column_complete g.1 ((samples_iff g).mp (orbit_samples g orbits))

theorem orbit_definite (orbits : ColumnOrbits K) : TripleDefinite Q e f :=
  g.1.no_loop_iff_triple.mp ((Projective.complete_iff g.1).mp (orbit_complete g orbits))

omit g in
theorem samples_return (cert : Observation.ReproducesKernel K) (samples : MatchingSamples K) :
    ∃ e, (∃ o, ConstantRow K o e) ∧ Projective.CompleteReadings (KernelEdges K) e ∧
      ∀ x y, KernelEdges K x y ↔ MeasuredEdges (Projective.metric (KernelEdges K) e true) x y := by
  obtain ⟨_,_,_,_,g⟩ := Observation.recognize_kernel.mp cert
  have h := decoded_kernel g
  obtain ⟨_,ho⟩ := h.1.ground.2.reflection.origin
  have col := (samples_iff h).mp samples
  exact ⟨_,⟨_,(h.constant _ _).mpr ⟨ho,rfl⟩⟩,column_complete h.1 col,column_return h.1 col⟩

#print axioms ColumnOrbits
#print axioms MatchingSamples
#print axioms decoded_kernel
#print axioms orbit_samples
#print axioms samples_iff
#print axioms orbit_complete
#print axioms orbit_definite
#print axioms samples_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
