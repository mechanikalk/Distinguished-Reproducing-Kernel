import BGExact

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
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- A single reversible line through G, retaining the product law
    as well as its two orientations. The first alternative leaves
    an already attained abscissa alone. -/
def BGLink (Q : X → X → Prop) (e o n j c x U z Z : X) : Prop :=
  SameRow Q x z ∨
    (¬ SameRow Q n x ∧ ¬ SameRow Q n z ∧
      BJThird Q e o n n j x U z ∧ BJThird Q e o n n j z Z x ∧
      ∃ m d, ZRational Q e o m ∧ ZRational Q e o d ∧
        BPLineAt Q e o n m d n j ∧ BPLineAt Q e o n m d x U ∧
        BPLineAt Q e o n m d z Z ∧ BPThird Q e o n c m d n x z)

/-- The trace selects the side. The other line reading decides
    if the input already has a tangent source or needs one chord
    through G. The ordinate of the input may have either sign. -/
theorem bg_link (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (all : BFExact Q e o K L i p n q c W j k a)
    (npt : BJPoint Q e o c n j) (tr : BJTrace Q e o K L i p n)
    (bad : ¬ BPFromContact Q e o c n)
    (trace : BJRule Q e o n c (fun x _ => BJTrace Q e o K L i p x))
    (even : BJRule Q e o n c (BFEven Q e o n c W))
    (pt : BJPoint Q e o c x U) (sq : BJTrace Q e o K L i p x)
    (ne : ¬ SameRow Q n x) :
    ∃ z Z, BJPoint Q e o c z Z ∧ BGLink Q e o n j c x U z Z ∧ BPFromContact Q e o c z := by
  obtain ⟨_,cases',test⟩ := bj_bits all pt
  rcases cases' with yes|no
  · exact ⟨x,U,pt,.inl am_refl,test.mpr ⟨sq,yes⟩⟩
  have ng : ¬ BFEven Q e o n c W n j := fun h => bad ((bj_bits all npt).2.2.mpr ⟨tr,h⟩)
  obtain ⟨m,d,z,rm,rd,rz,first,last,third,_⟩ :=
    bp_secant w kc lc hi hp pn two en curve npt.1 npt.2.1 npt.2.2 pt.1 pt.2.1 pt.2.2 ne
  obtain ⟨Z,rZ,onLine,onZ⟩ := third.2.2.1
  obtain ⟨l,v,nx,lz,mm⟩ := third.1
  have out : BJPoint Q e o c z Z := ⟨rz,rZ,onZ⟩
  have line : BJThird Q e o n n j x U z := ⟨m,l,v,nx,lz,mm,.inl ⟨ne,d,first,last⟩⟩
  have hit := (bj_bits all out).2.2.mpr
    ⟨(trace n j x U z Z npt pt out line).mpr ⟨fun _ => sq,fun _ => tr⟩,
      (even n j x U z Z npt pt out line).mpr ⟨fun h => (ng h).elim,fun h => (no h).elim⟩⟩
  have nz := fun eq => bad (bs_move_contact w hit (am_rev eq))
  obtain ⟨b,nb⟩ := (an_group w).reversible.toProbeSum.total n z
  have back : BJThird Q e o n n j z Z x :=
    ⟨m,b,v,nb,bp_swap w nx lz nb,mm,.inl ⟨nz,d,first,onLine⟩⟩
  exact ⟨z,Z,out,.inr ⟨ne,nz,line,back,m,d,rm,rd,first,last,onLine,third⟩,hit⟩

#print axioms BGLink
#print axioms bg_link
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
