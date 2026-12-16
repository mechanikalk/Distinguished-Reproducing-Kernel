import ReturnUnitSignActions
import ReturnUnitMirror
import ReturnUnitNegation
import ReturnUnitCenterBase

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

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- Commutation on all incidences forces a scalar at the marked point.
    The conjugation bridge forces this scalar to be self-adjoint.
    Consequently its norm equation becomes a square equation. -/
theorem mg_center_root (st : Start Q e f o) (c : mg_center Q M) (ea : M e a) :
    Adjoint Q e f a a ∧ Times Q e f a a e ∧ ∀ {x y}, M x y → ProjectiveScale Q e a x y := by
  have p := st.1.spine
  have lin : mg_central Q e M := fun D h => c.2.2 D (ix_pair_bridge st h)
  obtain ⟨⟨b,k,n⟩,sc⟩ := mg_central_unit st c.1 lin c.2.1 ea
  obtain ⟨D,d,ee,j⟩ := mg_mirror st
  obtain ⟨v,av⟩ := d.left a
  have star := j k.radial av
  have va : v=a := p.axis k.radial (c.2.2 D d ea ee av ea)
  have ba := (adjoint_unique p k star).trans va
  exact ⟨ba ▸ k,ba ▸ n,sc⟩

theorem mg_center_unique (st : Start Q e f o) (c : mg_center Q M) :
    ∃ r : mg_side Q e f, M e r.val ∧ (∀ {x y}, M x y → ProjectiveScale Q e r.val x y) ∧
      ∀ t : mg_side Q e f, (∀ {x y}, M x y → ProjectiveScale Q e t.val x y) → t=r := by
  obtain ⟨a,ea⟩ := c.1 e
  obtain ⟨_,sq,m⟩ := mg_center_root st c ea
  exact ⟨⟨a,sq⟩,ea,m,fun _ n => mg_central_sign_unique st.1.spine c.1 _ _ n m⟩

theorem mg_center_square (st : Start Q e f o) (c : mg_center Q M) :
    mg_central_involutive Q M ∧ ev_pull Q M ∧ Transport (Projective.pairing Q e) (SaturateRows Q M) := by
  obtain ⟨r,_,sc,_⟩ := mg_center_unique st c
  obtain ⟨d,h,i⟩ := (mg_central_signs_iff st c.1).mpr ⟨r,sc⟩
  exact ⟨i,mg_central_preserves st c.1 d h⟩

theorem mg_center_row (d : Bridge Q Q D) (i : D x a) (j : D y b) (r : SameRow Q x y) :
    SameRow Q a b := by
  intro t
  obtain ⟨u,ut⟩ := d.right t
  exact (d.edge i ut).symm.trans ((r u).trans (d.edge j ut))

theorem mg_center_refine (p : Spine Q e f o) (full : ∀ x, ∃ y, M x y)
    (c : mg_center Q N) (g : ∀ {x y}, M x y → ∃ z, N x z ∧ SameRow Q z y) :
    mg_center Q M := by
  refine ⟨full,?_,?_⟩
  · intro x y u v xu yv hit
    obtain ⟨a,i,au⟩ := g xu
    obtain ⟨b,j,bv⟩ := g yv
    exact p.symmetric ((bv u).mp (p.symmetric ((au b).mp (c.2.1 i j hit))))
  intro D d x u v a b xu xv ua vb
  obtain ⟨i,xi,iu⟩ := g xu
  obtain ⟨j,vj,jb⟩ := g vb
  obtain ⟨m,im⟩ := d.left i
  have ma := mg_center_row d im ua iu
  have mj := c.2.2 D d xi xv im vj
  exact fun t => (ma t).symm.trans ((mj t).trans (jb t))

theorem mg_center_id (Q : X → X → Prop) : mg_center Q Eq := by
  obtain ⟨d,c⟩ := mg_identity_center Q
  exact ⟨d.left,fun a b => (d.edge a b).mp,c⟩

theorem mg_center_neg (p : Spine Q e f o) : mg_center Q (po_neg Q o) := by
  obtain ⟨d,c⟩ := mg_negation_center p
  exact ⟨d.left,fun a b => (d.edge a b).mp,c⟩

/-- Exactly two classes on the point rows. The central transformation
    was only required to act everywhere and preserve contacts forward. -/
theorem mg_center_classify (st : Start Q e f o) : mg_center_law Q o := by
  have p := st.1.spine
  intro M
  constructor
  · intro c
    obtain ⟨r,_,sc,_⟩ := mg_center_unique st c
    exact ⟨c.1,mg_central_sign_action p r sc⟩
  rintro ⟨all,l|r⟩
  · exact mg_center_refine p all (mg_center_id Q) (fun a => ⟨_,rfl,l a⟩)
  exact mg_center_refine p all (mg_center_neg p) (fun a => ⟨_,r a,fun _ => Iff.rfl⟩)

#print axioms mg_center_root
#print axioms mg_center_unique
#print axioms mg_center_square
#print axioms mg_center_row
#print axioms mg_center_refine
#print axioms mg_center_id
#print axioms mg_center_neg
#print axioms mg_center_classify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
