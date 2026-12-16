import PolarPairs
import TransportBoundary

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

/-- A comparison of the real rows only. The target is any presentation
    with two distinguished elements and three operations. No law of its
    arithmetic is imported. -/
def pz_real (Q : X → X → Prop) (e o : X) (O E : Y)
    (plus minus times : Y → Y → Y) (F : X → Y → Prop) :=
  F o O ∧ F e E ∧ (∀ a, realRow Q e a → ∃ A, F a A) ∧ (∀ A, ∃ a, F a A) ∧
  (∀ a A, F a A → realRow Q e a) ∧
  ∀ a b A B, F a A → F b B →
    (SameRow Q a b ↔ A = B) ∧
    (∀ c, IntrinsicSum Q a b c → F c (plus A B)) ∧
    (∀ c, IntrinsicSum Q c b a → F c (minus A B)) ∧
    ∀ c, am_mul Q e o a b c → F c (times A B)

/-- The graph of the extension is defined directly. -/
def pz_extend (Q : X → X → Prop) (e o i : X) (F : X → Y → Prop) (x : X) (r : Y × Y) :=
  ∃ a b, F a r.1 ∧ F b r.2 ∧ pz_coord Q e o i a b x

theorem pz_match (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ii : am_mul Q e o i i n) (h : pz_real Q e o O E plus minus times F)
    {A B : Y} {Z : Y × Y} (fa : F a A) (fb : F b B) (gz : pz_extend Q e o i F z Z) :
    pz_coord Q e o i a b z ↔ (A,B) = Z := by
  obtain ⟨c,d,fc,fd,cd⟩ := gz
  obtain ⟨_,_,_,_,real,op⟩ := h
  have ac := (op _ _ _ _ fa fc).1
  have bd := (op _ _ _ _ fb fd).1
  apply Iff.trans (pz_read w en ii (real _ _ fa) (real _ _ fb) (real _ _ fc) (real _ _ fd) cd)
  exact ⟨fun p => Prod.ext (ac.mp p.1) (bd.mp p.2),
    fun p => ⟨ac.mpr (congrArg Prod.fst p),bd.mpr (congrArg Prod.snd p)⟩⟩

/-- A real comparison suffices to compare the whole complex line.
    The resulting graph is a bijection on rows. It preserves and reflects
    the two operations and the involution, and carries i to (0,1). -/
theorem pz_compare (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (ii : am_mul Q e o i i n) (h : pz_real Q e o O E plus minus times F) :
    let G := pz_extend Q e o i F
    tn_compare Q e o (E,O)
      (fun a b => (plus a.1 b.1,plus a.2 b.2))
      (fun a b => (minus (times a.1 b.1) (times a.2 b.2),
        plus (times a.1 b.2) (times a.2 b.1))) G ∧
    G i (O,E) ∧ (∀ a A, F a A → G a (A,O)) ∧
    (∀ a A, G a A → complexRow Q e a) ∧
    ∀ x y A B, G x A → G y B →
      (SameRow Q x y ↔ A = B) ∧ (am_star Q e o x y ↔ (A.1,minus O A.2) = B) := by
  have ai := ad_axis w ii
  have zero := (an_group w).reversible.zero (ra_origin w)
  have ref := h
  obtain ⟨fo,fe,front,back,real,op⟩ := h
  have embed : ∀ a A, F a A → pz_extend Q e o i F a (A,O) :=
    fun a _ fa => ⟨a,o,fa,fo,o,am_zero_right w ai,(zero a).2⟩
  refine ⟨⟨embed _ _ fe,?_,?_,?_⟩,⟨o,e,fo,fe,i,am_one_right w ai,(zero i).1⟩,embed,?_,?_⟩
  · intro x ax
    obtain ⟨a,b,ra,rb,ab⟩ := pz_decode w en ii ax
    obtain ⟨A,fa⟩ := front a ra
    obtain ⟨B,fb⟩ := front b rb
    exact ⟨(A,B),a,b,fa,fb,ab⟩
  · intro Z
    obtain ⟨a,fa⟩ := back Z.1
    obtain ⟨b,fb⟩ := back Z.2
    obtain ⟨x,ax,ab⟩ := pz_encode w ai (real _ _ fa) (real _ _ fb)
    exact ⟨x,ax,a,b,fa,fb,ab⟩
  · rintro x y z A B Z ⟨a,b,fa,fb,ab⟩ ⟨c,d,fc,fd,cd⟩ gz
    have ra := rw_line.mp (real _ _ fa).1
    have rb := rw_line.mp (real _ _ fb).1
    have rc := rw_line.mp (real _ _ fc).1
    have rd := rw_line.mp (real _ _ fd).1
    constructor
    · obtain ⟨u,_,ac,_⟩ := ah_sum w ra rc
      obtain ⟨v,_,bd,_⟩ := ah_sum w rb rd
      exact (pz_add w ai ab cd ac bd).trans (pz_match w en ii ref
        ((op _ _ _ _ fa fc).2.1 _ ac) ((op _ _ _ _ fb fd).2.1 _ bd) gz)
    obtain ⟨p,ac,_⟩ := am_total w ra c
    obtain ⟨q,bd,_⟩ := am_total w rb d
    obtain ⟨r,ad,_⟩ := am_total w ra d
    obtain ⟨s,bc,_⟩ := am_total w rb c
    obtain ⟨u,_,uq,_⟩ := ah_subtract w (am_closed w ac rc) (am_closed w bd rd)
    obtain ⟨v,_,rs,_⟩ := ah_sum w (am_closed w ad rd) (am_closed w bc rc)
    have fp := (op _ _ _ _ fa fc).2.2.2 _ ac
    have fq := (op _ _ _ _ fb fd).2.2.2 _ bd
    have fr := (op _ _ _ _ fa fd).2.2.2 _ ad
    have fs := (op _ _ _ _ fb fc).2.2.2 _ bc
    exact (pz_product w en ii ra rb rc rd ab cd ac bd ad bc uq rs).trans
      (pz_match w en ii ref ((op _ _ _ _ fp fq).2.2.1 _ uq) ((op _ _ _ _ fr fs).2.1 _ rs) gz)
  · rintro _ _ ⟨_,_,fa,fb,_,ib,au⟩
    exact rw_line.mpr (an_sum_axis w (rw_line.mp (real _ _ fa).1)
      (am_closed w ib (rw_line.mp (real _ _ fb).1)) au)
  rintro x y A B ⟨a,b,fa,fb,ab⟩ gy
  constructor
  · obtain ⟨c,d,fc,fd,cd⟩ := gy
    have ac := (op _ _ _ _ fa fc).1
    have bd := (op _ _ _ _ fb fd).1
    exact (pz_pair_eq w en ii (real _ _ fa) (real _ _ fb) (real _ _ fc) (real _ _ fd) ab cd).trans
      ⟨fun p => Prod.ext (ac.mp p.1) (bd.mp p.2),
        fun p => ⟨ac.mpr (congrArg Prod.fst p),bd.mpr (congrArg Prod.snd p)⟩⟩
  obtain ⟨d,bd,db⟩ := (an_group w).inverse b
  exact (pz_reflect w en ii (real _ _ fa) (real _ _ fb) ab bd).trans
    (pz_match w en ii ref fa ((op _ _ _ _ fo fb).2.2.1 _ db) gy)

#print axioms pz_real
#print axioms pz_extend
#print axioms pz_match
#print axioms pz_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
