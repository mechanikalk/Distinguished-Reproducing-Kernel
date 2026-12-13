import NativeStateSymmetryBase

/-! The horizontal pencil admits every active representative as its mark. The same exchange, extended on equal output rows, covers each new diagonal. -/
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

def RemarkSwap (Q S : X → X → Prop) (x y : X) :=
  ∃ u, S x u ∧ SameRow Q u y

variable (p : Spine Q e f o)
include p

theorem remark_bridge (d : Bridge Q Q S) : Bridge Q Q (RemarkSwap Q S) := by
  constructor
  · intro x
    obtain ⟨y,s⟩ := d.left x
    exact ⟨y,y,s,fun _ => Iff.rfl⟩
  · intro y
    obtain ⟨x,s⟩ := d.right y
    exact ⟨x,y,s,fun _ => Iff.rfl⟩
  · rintro x y u v ⟨a,xa,au⟩ ⟨b,yb,bv⟩
    have symm (x y) : Q x y ↔ Q y x := ⟨p.symmetric,p.symmetric⟩
    exact (d.edge xa yb).trans ((au b).trans
      ((symm _ _).trans ((bv u).trans (symm _ _))))

theorem remark_scale (ra : Radial Q e a) (na : ¬ Origin Q a) :
    ParallelOrbit Q a := by
  intro x rx nx
  obtain ⟨M,m,mo,ma⟩ := p.normalize ra na
  obtain ⟨N,n,no,nx⟩ := p.normalize ((p.pencil ra na _).mp rx) nx
  exact ⟨_,o,parallel_join (parallel_reverse m) (parallel_reverse n),p.origin,
    ⟨o,mo,no⟩,e,ma,nx⟩

theorem remark_ray (ck : Corner Q e f k) (rw : Radial Q k w)
    (rows : SameRow Q w y) (ny : ¬ Origin Q y) (rx : Radial Q y x) :
    Aligned Q k x := by
  obtain ⟨z,nz,s⟩ := p.perp k
  have nk := (p.diagonal ck).1
  have sy : Same Q z o y := link (p.on_ray nz nk s rw) (fun u _ => rows u)
  exact p.common_silent nz nk s (p.on_ray nz ny sy rx)

variable (d : Bridge Q Q S) (ef : S e f) (fe : S f e)
  (fix : ∀ {k x}, Corner Q e f k → Radial Q k x → S x x)
include d ef fe fix

theorem remark_reverse (ra : Radial Q e a) (ab : S a b) : S b a := by
  obtain ⟨_,bc⟩ := d.left b
  obtain ⟨_,_,ga⟩ := p.cover a
  have gb := p.exchange_grid d ef fe fix ga ab
  have gc := p.exchange_grid d ef fe fix gb bc
  exact p.axis ra (p.labels gc ga) ▸ bc

theorem remark_at (ra : Radial Q e a) (na : ¬ Origin Q a) (ab : S a b) :
    Spine Q a b o := by
  have nb : ¬ Origin Q b := fun h => na ((d.origin ab).mpr h)
  obtain ⟨_,s,_,r⟩ := d.ray ef ra
  have dir := p.aligned_probe p.upright nb ⟨_,r,d.same_row s ab⟩
  have axis := p.pencil ra na
  refine ⟨p.origin,p.pin,na,fun x => (axis x).trans ((p.low x).trans (dir o x)),
    fun rx nx t => (p.pencil ((axis _).mp rx) nx _).trans (axis t).symm,
    fun _ => p.symmetric,?_,?_,?_,remark_scale p ra na⟩
  · refine ⟨_,remark_bridge p d,⟨b,ab,fun _ => Iff.rfl⟩,
      ⟨a,remark_reverse p d ef fe fix ra ab,fun _ => Iff.rfl⟩,?_⟩
    intro k x ck rx
    have ak := (p.change ra na a k).mp ck.1
    have bk := (dir b k).mpr ck.2
    have nk : ¬ Origin Q k := by
      intro z
      have ao := p.silent ra (p.pin z ▸ flip ak)
      exact na (ao.symm ▸ p.origin)
    obtain ⟨j,w,cj,rw,aw⟩ := p.diag_point ra
    have bw := d.same ef ab (fix cj rw) aw
    have rows := p.separate (link (flip aw) ak) (link (flip bw) bk)
    obtain ⟨t,rt,tx⟩ := remark_ray p cj rw rows nk rx
    obtain ⟨u,xu⟩ := d.left x
    refine ⟨u,xu,?_⟩
    intro v
    obtain ⟨l,lv⟩ := d.right v
    exact (d.edge xu lv).symm.trans ((tx l).symm.trans
      ((d.edge (fix cj rt) lv).trans (tx v)))
  · intro x
    obtain ⟨_,y,h,xy,ry,back⟩ := p.orbits x
    exact ⟨_,y,h,xy,(axis _).mpr ry,back⟩
  · intro x
    obtain ⟨_,y,m,xy,sy⟩ := p.center x
    exact ⟨_,y,⟨m.toParallel,fun h => (dir _ _).mp (m.along h)⟩,xy,
      (p.change ra na _ _).mpr sy⟩

omit d ef fe fix in
theorem remark_spine (ra : Radial Q e a) (na : ¬ Origin Q a) : ∃ b, Spine Q a b o := by
  obtain ⟨_,d,ef,fe,fix⟩ := p.exchange
  obtain ⟨b,ab⟩ := d.left a
  exact ⟨b,remark_at p d ef fe fix ra na ab⟩

#print axioms RemarkSwap
#print axioms remark_bridge
#print axioms remark_scale
#print axioms remark_ray
#print axioms remark_reverse
#print axioms remark_at
#print axioms remark_spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
