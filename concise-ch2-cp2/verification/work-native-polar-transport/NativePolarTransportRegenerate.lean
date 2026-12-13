import NativePolarTransportDatum

/-! Reapply the input tests to the two reconstructed tables. Only pointwise agreement of the incidence relations is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem parallel_under (g : Equivalent Q P) (m : Generation.Parallel Q M) :
    Generation.Parallel P M :=
  ⟨m.total,m.onto,fun nk u v => (g.same _ _ _).symm.trans
    ((m.compare (fun z => nk ((g.origin _).mp z)) u v).trans (g.same _ _ _))⟩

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

theorem regenerate (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (k : Agree K (Dual Q e true)) (l : Agree L (Dual Q e false)) : Partners K L e f o := by
  have g : Equivalent Q (KernelEdges K) :=
    fun x y => (dual_edges p a c x y).trans (k.edges x y).symm
  have r := spine_under g p
  have h : Anchor (KernelEdges K) e := by
    obtain ⟨_,_,s,t,u,v⟩ := a
    exact ⟨_,_,(g.origin _).mp s,(g.radial _ _).mp t,(g.sum _ _ _).mp u,(g _ _).mp v⟩
  have j := (central_iff p).mpr c
  have v : Central (KernelEdges K) e o :=
    fun _ _ m n => j _ _ (parallel_under g.reverse m) (parallel_under g.reverse n)
  exact partners_iff.mpr ⟨r,h,(central_iff r).mp v,
    fun x y z => (k x y z).trans (g.dual e true x y z),
    fun x y z => (l x y z).trans (g.dual e false x y z)⟩

#print axioms parallel_under
#print axioms spine_under
#print axioms regenerate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
