import ReturnHomogeneousRight

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

open HistoricalGram
variable {s : Bool} {q r : X} {A B C U V W : X × X × X}


/-- Recover the Gram formula directly on homogeneous representatives.
The denominator d is H(A,A)H(B,B), and c is H(A,B)H(B,A). -/
theorem hg_gram (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (aa : hg_form Q e f s A A u) (bb : hg_form Q e f s B B v)
    (ab : hg_form Q e f s A B a) (ba : hg_form Q e f s B A b)
    (uv : Times Q e f u v d) (prod : Times Q e f a b c) :
    hg_read Q e f o s A B q t ↔ ¬ Origin Q d ∧ Plus Q e f t q e ∧ Times Q e f t d c := by
  have ops := Seed.moves p.incidence p.moves
  have ru := (product_axes uv).1
  have rv := (product_axes uv).2
  rcases p.split rv with ov|nv
  · refine ⟨?_,fun h => ((live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr uv) h.1).2 ov).elim⟩
    rintro ⟨_,_,_,_,_,_,_,_,yy,_,ny,_⟩
    exact (ny (hg_unique p bb yy ▸ ov)).elim
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,kv,kb,mr,_,_⟩ :=
    hg_split p ha hb aa bb ab ba nv
  obtain ⟨_,vb⟩ := p.product rv (product_axes prod).2
  have mv := p.associate kb (comm vb) (hg_chain p kv vb prod)
  apply (hg_ratios p ha hb aa bb ab ba nv kv kb mr).trans
  constructor
  · rintro ⟨nu,qu,tu⟩
    exact ⟨p.product_nonzero nu nv uv,(HistoricalGram.unit_sum p nu tu qu).mp mr,
      (HistoricalGram.cancel_pole p nv uv mv).mpr tu⟩
  rintro ⟨nd,sum,td⟩
  have tu := (HistoricalGram.cancel_pole p nv uv mv).mp td
  obtain ⟨_,qu⟩ := p.product ((p.incidence.projective_plus p.moves _ _ _).mpr sum).2.1 ru
  have eq := ops.cancel p.origin (p.right_dist sum tu qu (p.unit_left ru)) mr
  exact ⟨(live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr uv) nd).1,eq ▸ qu,tu⟩

/-- A transpose of the two-by-two Gram block preserves both readings,
including their joint domain. This includes any antiunitary action. -/
theorem hg_transpose (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (hu : hg_vector Q e U) (hv : hg_vector Q e V)
    (aa : hg_form Q e f s A A u) (bb : hg_form Q e f s B B v)
    (ab : hg_form Q e f s A B a) (ba : hg_form Q e f s B A b)
    (uu : hg_form Q e f s U U u) (vv : hg_form Q e f s V V v)
    (vu : hg_form Q e f s V U a) (uv : hg_form Q e f s U V b) :
    hg_read Q e f o s A B q t ↔ hg_read Q e f o s U V q t := by
  obtain ⟨_,d⟩ := p.product (hg_adj p aa aa).1 (hg_adj p bb bb).1
  obtain ⟨_,c⟩ := p.product (hg_adj p ba ab).1 (hg_adj p ab ba).1
  exact (hg_gram p comm ha hb aa bb ab ba d c).trans
    (hg_gram p comm hu hv uu vv uv vu d (comm c)).symm

/-- The coordinatewise involution on the recovered homogeneous carrier. -/
def hg_star (Q : X → X → Prop) (e f : X) (A U : X × X × X) :=
  Adjoint Q e f A.1 U.1 ∧ Adjoint Q e f A.2.1 U.2.1 ∧ Adjoint Q e f A.2.2 U.2.2

theorem hg_star_exists (p : Spine Q e f o) (ha : hg_vector Q e A) :
    ∃ U, hg_star Q e f A U ∧ hg_star Q e f U A ∧ ∀ V, hg_star Q e f A V → V=U := by
  obtain ⟨a,x⟩ := adjoint_exists p ha.1
  obtain ⟨b,y⟩ := adjoint_exists p ha.2.1
  obtain ⟨c,z⟩ := adjoint_exists p ha.2.2
  exact ⟨(a,b,c),⟨x,y,z⟩,⟨x.reverse p,y.reverse p,z.reverse p⟩,
    fun _ r => hg_eq (adjoint_unique p r.1 x) (adjoint_unique p r.2.1 y) (adjoint_unique p r.2.2 z)⟩

theorem hg_star_slot (p : Spine Q e f o) (comm : Abelian Q e f)
    (ax : Adjoint Q e f a x) (by' : Adjoint Q e f b y) (ab : hg_slot Q e f a b u) :
    hg_slot Q e f y x u := by
  obtain ⟨_,bd,ad⟩ := ab
  obtain rfl := adjoint_unique p bd by'
  exact ⟨a,ax.reverse p,comm ad⟩

theorem hg_star_form (p : Spine Q e f o) (comm : Abelian Q e f)
    (au : hg_star Q e f A U) (bv : hg_star Q e f B V) (ab : hg_form Q e f s A B a) :
    hg_form Q e f s V U a := by
  obtain ⟨_,_,_,_,x,y,z,yz,h⟩ := ab
  exact ⟨_,_,_,_,hg_star_slot p comm au.1 bv.1 x,hg_star_slot p comm au.2.1 bv.2.1 y,
    hg_star_slot p comm au.2.2 bv.2.2 z,yz,h⟩

theorem hg_star_read (p : Spine Q e f o) (comm : Abelian Q e f)
    (au : hg_star Q e f A U) (bv : hg_star Q e f B V) :
    hg_read Q e f o s A B q t ↔ hg_read Q e f o s U V q t := by
  have ha : hg_vector Q e A := ⟨au.1.radial,au.2.1.radial,au.2.2.radial⟩
  have hb : hg_vector Q e B := ⟨bv.1.radial,bv.2.1.radial,bv.2.2.radial⟩
  have hu : hg_vector Q e U := ⟨au.1.1,au.2.1.1,au.2.2.1⟩
  have hv : hg_vector Q e V := ⟨bv.1.1,bv.2.1.1,bv.2.2.1⟩
  obtain ⟨_,_,aa⟩ := hg_value p s ha ha
  obtain ⟨_,_,bb⟩ := hg_value p s hb hb
  obtain ⟨_,_,ab⟩ := hg_value p s ha hb
  obtain ⟨_,_,ba⟩ := hg_value p s hb ha
  exact hg_transpose p comm ha hb hu hv aa bb ab ba
    (hg_star_form p comm au au aa) (hg_star_form p comm bv bv bb)
    (hg_star_form p comm au bv ab) (hg_star_form p comm bv au ba)

#print axioms hg_gram
#print axioms hg_transpose
#print axioms hg_star
#print axioms hg_star_exists
#print axioms hg_star_slot
#print axioms hg_star_form
#print axioms hg_star_read

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
