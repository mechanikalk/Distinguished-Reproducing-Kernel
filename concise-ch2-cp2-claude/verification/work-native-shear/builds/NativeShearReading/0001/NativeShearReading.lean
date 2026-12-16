import NativeShearDecoder

/-! One compact graph determines the two labelled tables, both sign domains, and the arithmetic constructed by the column moves. -/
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
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def ColumnPartner (A : X → X → X → Prop) (x y z : X) :=
  ∃ e, Flow.UnitMark A e ∧ ReverseValue (Flow.Contact A) e (FromColumn A) x y z

def ColumnRecovery (Q : X → X → Prop) (e f o : X) (K A : X → X → X → Prop) :=
  let P := Flow.Contact A
  Equivalent Q P ∧ (∀ u, Flow.UnitMark A u ↔ u=e) ∧ ColumnArithmetic Q e f A ∧
  Agree (FromColumn A) K ∧ Reconstructs P e f o (FromColumn A) ∧
  Agree (ColumnPartner A) (ReverseValue Q e K) ∧
  (∀ x y q t, SignedRead A true x y q t ↔ ColumnRead Q e f (Follow Q e) x y q t) ∧
  (∀ x y q t, SignedRead A false x y q t ↔ ColumnRead Q e f (OtherScale Q e) x y q t) ∧
  (∀ x y, ReturnGraph Q e f o x y ↔ ReturnGraph P e f o x y)

theorem column_recovery (h : Reconstructs Q e f o K) (v : OneColumn Q e f A) :
    ColumnRecovery Q e f o K A := by
  have s := (direct_dual.mp h).1
  obtain ⟨g,m⟩ := column_unit s v
  have c := from_column h v
  have r := (h.under g).replace c
  have dec (b : Bool) (x y q t : X) : SignedRead A b x y q t ↔ Projective.metric Q e b x y q t :=
    (Flow.identify m (fun a => Projective.metric (Flow.Contact A) a b x y q t)).trans
      (g.metric e b x y q t).symm
  refine ⟨g,m,column_arithmetic s (Flow.arithmetic g m),c,r,?_,
    fun x y q t => (dec true x y q t).trans (columns_compact s x y q t).symm,
    fun x y q t => (dec false x y q t).trans (columns_other s x y q t).symm,graph_under g⟩
  intro x y z
  exact (Flow.identify m (fun a => ReverseValue (Flow.Contact A) a (FromColumn A) x y z)).trans
    ((r.both.2.2 x y z).trans ((g.dual e false x y z).symm.trans (h.both.2.2 x y z).symm))

theorem column_domains (s : Start Q e f o) (x y : X) :
    (∃ q t, ColumnRead Q e f (Follow Q e) x y q t ∧
      ∀ u v, ColumnRead Q e f (Follow Q e) x y u v → u=q ∧ v=t) ∧
    ((∃ q t, ColumnRead Q e f (OtherScale Q e) x y q t) ↔ FreePair Q x y) := by
  have p := s.1.spine
  have a := s.from_contact
  obtain ⟨q,t,h,m⟩ := metric_value p a x y
  exact ⟨⟨q,t,(columns_compact s x y q t).mpr h,fun u v k =>
    m u v ((columns_compact s x y u v).mp k)⟩,
    (exists_congr fun u => exists_congr fun w => columns_other s x y u w).trans
      ((projection_domains p a false x y).1.trans (signed_domains p a x y).2)⟩

#print axioms ColumnPartner
#print axioms ColumnRecovery
#print axioms column_recovery
#print axioms column_domains
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
