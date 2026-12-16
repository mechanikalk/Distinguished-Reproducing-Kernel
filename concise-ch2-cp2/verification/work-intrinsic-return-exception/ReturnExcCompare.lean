import ReturnExcBridge



set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O : Y}
variable {N' : Y → Y → Prop} {u' v' w' : Y}

/-- Compare two presentations, possibly on different point types.
    Match one input x to u', and the output y to w'. The other motion
    sends u' to v'. Agreement of these two rows is equivalent both
    to matching the units and to carrying either whole signed table. -/
theorem ex_compare (g : ex_joint Q e o M) (h : ex_joint R E O N')
    (d : Bridge Q R G) (xu : G x u') (yw : G y w') (xy : M x y) (uv : N' u' v') :
    (SameRow R w' v' ↔ G e E) ∧
    ∀ sign, SameRow R w' v' ↔ ir_carry G (Dual Q e sign) (Dual R E sign) := by
  obtain ⟨p,Z,T,J,A,_,B,j,sep,ea,ob,_⟩ := ir_iff.mp (ex_reconstruct h)
  let H := fun x z => ∃ y, G x y ∧ J y z
  have b : Bridge Q T H := by
    constructor
    · intro i
      obtain ⟨m,im⟩ := d.left i
      obtain ⟨u,mu⟩ := j.left m
      exact ⟨u,m,im,mu⟩
    · intro u
      obtain ⟨m,mu⟩ := j.right u
      obtain ⟨i,im⟩ := d.right m
      exact ⟨i,m,im,mu⟩
    rintro _ _ _ _ ⟨m,im,mu⟩ ⟨n,kn,nv⟩
    exact (d.edge im kn).trans (j.edge mu nv)
  obtain ⟨L,el⟩ := b.left e
  obtain ⟨I,oi⟩ := b.left o
  obtain ⟨U,du⟩ := j.left u'
  obtain ⟨V,dv⟩ := j.left v'
  obtain ⟨W,dw⟩ := j.left w'
  have left := ex_present g b el oi sep
  have right := ex_present h j ea ob sep
  have l : ir_push H M U W := ⟨x,y,⟨_,xu,du⟩,⟨_,yw,dw⟩,xy⟩
  have r : ir_push J N' U V := ⟨_,_,du,dv,uv⟩
  have unit := (ir_push_row j dw dv).trans
    (tr_local_unit (tr_weaken left) (tr_weaken right) l r)
  have names : L=A ↔ G e E := by
    constructor
    · intro eq
      subst L
      obtain ⟨t,et,ta⟩ := el
      have tE : t=E := p (.inl rfl) (j.flip.same_row ta ea)
      exact tE ▸ et
    intro k
    exact sep _ _ (b.same_row el ⟨E,k,ea⟩)
  have link := unit.trans names
  refine ⟨link,?_⟩
  intro sign
  constructor
  · intro row
    exact ex_labels g d (link.mp row) p sign
  intro carry
  have same : Agree (Dual T L sign) (Dual T A sign) := by
    have a : ir_carry H (Dual Q e sign) (Dual T L sign) := ex_labels g b el (fun _ row => sep _ _ row) sign
    have c : ir_carry J (Dual R E sign) (Dual T A sign) := ex_labels h j ea (fun _ row => sep _ _ row) sign
    intro i k t
    obtain ⟨m,u,mu,ui⟩ := b.right i
    obtain ⟨n,v,nv,vk⟩ := b.right k
    obtain ⟨s,w,sw,wt⟩ := b.right t
    exact (a ⟨u,mu,ui⟩ ⟨v,nv,vk⟩ ⟨w,sw,wt⟩).symm.trans
      ((carry mu nv sw).trans (c ui vk wt))
  apply (ir_push_row j dw dv).mpr
  have cmp := tr_compare left right l r
  cases sign with
  | false => exact cmp.2.mpr same
  | true => exact cmp.1.mpr same

#print axioms ex_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
