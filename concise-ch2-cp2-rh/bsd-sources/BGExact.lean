import BGSelect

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

/-- All sources of a single tangent output. The first abscissa is
    selected by either of two independent square tests. -/
def BGExact (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n c W k z : X) : Prop :=
  ∃ x U y V r t m R, BGPair Q e o n c W k x U y V r t m R ∧
    BGBoth Q e o c x U z ∧ BGBoth Q e o c y V z ∧
    BPSquare Q e o r ∧ ¬ BPSquare Q e o t ∧
    BJTrace Q e o K L i p x ∧ ¬ BJTrace Q e o K L i p y ∧
    (∀ v, IntrinsicSum Q z n v → BGDistance Q e o r t m v) ∧
    ∀ u Y, BJPoint Q e o c u Y →
      (BGSource Q e o c u Y z ↔ SameRow Q u x ∨ SameRow Q u y) ∧
      (BGSource Q e o c u Y z ∧ BJTrace Q e o K L i p u ↔ SameRow Q u x)

theorem bg_order (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (pair : BGPair Q e o n c W k x U y V r t m R)
    (src : BGSource Q e o c x U z) (yes : BJTrace Q e o K L i p x)
    (no : ¬ BJTrace Q e o K L i p y) : BGExact Q e o K L i p n c W k z := by
  have out := bg_exchange w kc lc hi hp pn two en curve pair src
  obtain ⟨pt,other,_,xr,yt,nr,nt,_⟩ := id pair
  have sq := (bg_filter w kc lc hi hp pn two en curve nn qj pt xr nr).mp yes
  have ns := fun h => no ((bg_filter w kc lc hi hp pn two en curve nn qj other yt nt).mpr h)
  refine ⟨x,U,y,V,r,t,m,R,pair,bg_both w curve.1 src,bg_both w curve.1 out,
    sq,ns,yes,no,fun _ zv => bg_distance w kc lc hi hp pn two en curve pair src zv,?_⟩
  intro u Y onU
  have only := fun hit => bg_only w kc lc hi hp pn two en curve nn qj Wn pair src (u:=u) (Y:=Y) hit
  refine ⟨⟨only,?_⟩,⟨?_,fun same =>
    ⟨bg_vertical w src onU (am_rev same),bg_trace_move w yes (am_rev same)⟩⟩⟩
  · rintro (eq|eq)
    · exact bg_vertical w src onU (am_rev eq)
    exact bg_vertical w out onU (am_rev eq)
  rintro ⟨hit,tr⟩
  exact (only hit).resolve_right (fun eq => no (bg_trace_move w tr eq))

theorem bg_exact (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o)
    (anchor : BJPoint Q e o c W o)
    (all : BFExact Q e o K L i p n q c W j k a)
    (law : BJRule Q e o n c (fun x _ => BJTrace Q e o K L i p x)) :
    BPFromContact Q e o c z ↔ BGExact Q e o K L i p n c W k z := by
  constructor
  · intro hit
    obtain ⟨x,U,src⟩ := bg_source.mp hit
    obtain ⟨y,V,r,t,m,R,pair⟩ :=
      bg_anchor w kc lc hi hp pn two en curve nn qj Wn src.1 (bg_live w curve.1 src)
    rcases bg_select all anchor law pair with ⟨yes,no⟩|⟨yes,no⟩
    · exact bg_order w kc lc hi hp pn two en curve nn qj Wn pair src yes no
    have one := zr_whole w (.inl (count_one w))
    have rev := bg_reverse w (zr_add w one one two) pair
    exact bg_order w kc lc hi hp pn two en curve nn qj Wn rev
      (bg_exchange w kc lc hi hp pn two en curve pair src) yes no
  rintro ⟨x,U,_,_,_,_,_,_,_,both,_⟩
  exact bg_source.mpr ⟨x,U,both.1⟩

#print axioms BGExact
#print axioms bg_order
#print axioms bg_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
