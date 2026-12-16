import PolarComparison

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput
variable {plus minus times : Y → Y → Y}

/-- Once the comparison on real rows and the image of i are fixed,
    a second comparison has exactly the same graph on the scalar line.
    No choice of representatives is needed. -/
theorem pz_unique (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ii : am_mul Q e o i i n) (h : pz_real Q e o O E plus minus times F)
    {G : X → Y × Y → Prop}
    (g : tn_compare Q e o (E,O)
      (fun a b => (plus a.1 b.1,plus a.2 b.2))
      (fun a b => (minus (times a.1 b.1) (times a.2 b.2),
        plus (times a.1 b.2) (times a.2 b.1))) G)
    (gi : G i (O,E)) (gr : ∀ a A, F a A → G a (A,O))
    (ax : complexRow Q e x) (Z : Y × Y) :
    G x Z ↔ pz_extend Q e o i F x Z := by
  obtain ⟨k,ki,kr,_,_⟩ := pz_compare w en ii h
  obtain ⟨a,b,sa,sb,t,ib,at'⟩ := pz_decode w en ii ax
  obtain ⟨A,fa⟩ := h.2.2.1 a sa
  obtain ⟨B,fb⟩ := h.2.2.1 b sb
  have rt : complexRow Q e t := rw_line.mpr (am_closed w ib (rw_line.mp sb.1))
  obtain ⟨C,gc⟩ := g.2.1 _ rt
  obtain ⟨D,kd⟩ := k.2.1 _ rt
  have p := (g.2.2.2 _ _ _ _ _ _ gi (gr b B fb) gc).2.mp ib
  have q := (k.2.2.2 _ _ _ _ _ _ ki (kr b B fb) kd).2.mp ib
  have cd := p.symm.trans q
  have kc : pz_extend Q e o i F t C := cd.symm ▸ kd
  obtain ⟨U,gu⟩ := g.2.1 x ax
  obtain ⟨V,kv⟩ := k.2.1 x ax
  constructor
  · intro gz
    have pz := (g.2.2.2 _ _ _ _ _ _ (gr a A fa) gc gz).1.mp at'
    have pv := (k.2.2.2 _ _ _ _ _ _ (kr a A fa) kc kv).1.mp at'
    exact (pv.symm.trans pz) ▸ kv
  intro kz
  have pz := (k.2.2.2 _ _ _ _ _ _ (kr a A fa) kc kz).1.mp at'
  have pu := (g.2.2.2 _ _ _ _ _ _ (gr a A fa) gc gu).1.mp at'
  exact (pu.symm.trans pz) ▸ gu

/-- Even the real lines of the two inhabited examples cannot both
    correspond to a single fixed reference with the stated operations. -/
theorem pz_real_gap (Y : Type) (O E : Y) (plus minus times : Y → Y → Y) :
    ¬ ∀ (X : Type) (Q : X → X → Prop) e o K L, ty_common Q e o K L →
        tn_components Q e o → ∃ F, pz_real Q e o O E plus minus times F := by
  intro all
  have transfer {Z : Type} {Q : Z → Z → Prop} {e o f : Z} {M D P : Z → Z → Prop}
      (w : rw_marked Q e o f M D P) :
      let mul (a b : Y × Y) := (minus (times a.1 b.1) (times a.2 b.2),
        plus (times a.1 b.2) (times a.2 b.1))
      tx_root Q e o ↔ ∃ r, mul r (mul r r) = (plus E E,plus O O) := by
    obtain ⟨_,h⟩ := all _ _ _ _ _ _ (ty_build w) (tn_build w)
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    obtain ⟨i,_,_,_,ii,_⟩ := an_quarter w en
    exact tn_transfer w (pz_compare w en ii h).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,n,miss,hit⟩ := tx_pair
  exact miss ((transfer w).mpr ((transfer n).mp hit))

#print axioms pz_unique
#print axioms pz_real_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
