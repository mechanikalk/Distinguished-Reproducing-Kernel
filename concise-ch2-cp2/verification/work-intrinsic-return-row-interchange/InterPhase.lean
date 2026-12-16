import InterTables
import ReturnArithmeticField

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

/-- Any scalar motion closes the two cyclic paths once the reference
    arithmetic has been derived. The output of the first path is the
    literal endpoint of the second one, even on repeated rows. -/
theorem ixc_path (w : rw_marked Q e o f M D P) (ri : Aligned Q e i)
    (p : sc_pair Q A B) (ea : A e a) :
    op_path (am_mul Q e o i) A B e a := by
  obtain ⟨b,be⟩ := p.2.1.2.1 e
  obtain ⟨c,bc,_⟩ := am_total w ri b
  obtain ⟨z,cz⟩ := p.1.1 c
  obtain ⟨d,da⟩ := p.2.1.2.1 a
  obtain ⟨r,br⟩ := p.1.1 b
  obtain ⟨s,is⟩ := p.1.1 i
  have dr := az_normal w p ea da be br
  have si := ah_reverse w ri (am_of (o := o) p ea is)
  have sb := am_compose w (am_of p ea is) bc (am_of p ea cz)
  have iz := am_total w ri r
  obtain ⟨u,iru,_⟩ := iz
  have su := am_compose w si (am_of p ea br) iru
  exact ⟨b,c,d,z,be,bc,cz,da,am_move w iru am_refl (am_rev dr)
    (am_congr w su sb am_refl am_refl)⟩

/-- The two mixed comparisons are opposites. This is skew-adjointness
    on the whole plane, with the sign given by intrinsic addition. -/
theorem ixc_skew (w : rw_marked Q e o f M D P) (ij : am_star Q e o i j)
    (neg : IntrinsicSum Q i j o) (xu : am_mul Q e o i x u) (yv : am_mul Q e o i y v)
    (p : ap_value Q e o u y a) (q : ap_value Q e o x v b) :
    IntrinsicSum Q a b o := by
  obtain ⟨k,h,_⟩ := ap_total w x y
  obtain ⟨r,ik,_⟩ := am_total w (am_star_axis w ij) k
  obtain ⟨s,jk,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) k
  have ar := ap_unique w p (ap_linear w h xu ik)
  have bs := ap_unique w q (ah_right w h ij yv (ah_reverse w h.1 jk))
  exact (ag_rows w ar bs am_refl).mpr (ad_right w (an_group w) neg ik jk am_zero_left)


/-- Multiplication by i preserves the full Hermitian comparison.
    The reversed scalar j is both its adjoint and its inverse. -/
theorem ixc_unitary (w : rw_marked Q e o f M D P) (ij : am_star Q e o i j)
    (ji : am_mul Q e o j i e) (xu : am_mul Q e o i x u) (yv : am_mul Q e o i y v) :
    ap_value Q e o x y a ↔ ap_value Q e o u v a := by
  obtain ⟨k,h,_⟩ := ap_total w x y
  obtain ⟨r,ik,_⟩ := am_total w (am_star_axis w ij) k
  have uy := ap_linear w h xu ik
  obtain ⟨t,jr,_⟩ := am_total w (ad_axis w ji) r
  have jk := am_move w jr am_refl am_refl (am_rev (am_assoc w ji ik am_one_left jr))
  have uv := ah_right w uy ij yv (ah_reverse w uy.1 jk)
  exact ⟨fun t => ap_compat w uv am_refl am_refl (ap_unique w h t),
    fun t => ap_compat w h am_refl am_refl (ap_unique w uv t)⟩

theorem ixc_values (w : rw_marked Q e o f M D P)
    (r : Concise.ContactInput.readings Q e K L)
    (eq : ∀ a, ap_value Q e o x y a ↔ ap_value Q e o u v a) :
    (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z) := by
  obtain ⟨k,l⟩ := (tl_formula w).mp r
  constructor
  · apply (k x y z).trans
    refine Iff.trans ?_ (k u v z).symm
    exact ⟨fun ⟨a,h,g⟩ => ⟨a,(eq _).mp h,g⟩,
      fun ⟨a,h,g⟩ => ⟨a,(eq _).mpr h,g⟩⟩
  apply (l x y z).trans
  refine Iff.trans ?_ (l u v z).symm
  exact ⟨fun ⟨a,b,c,h,g⟩ => ⟨a,b,c,(eq _).mp h,g⟩,
    fun ⟨a,b,c,h,g⟩ => ⟨a,b,c,(eq _).mpr h,g⟩⟩

/-- The same reconstructed datum admits the interchange as its turn
    and a skew-adjoint square root of negation as its fixed motion. -/
theorem ixc_operators (h : transverse Q) :
    ∃ e o f M D i n, let P := am_mul Q e o i
      rw_marked Q e o f M D P ∧ IntrinsicSum Q e n o ∧ P i n ∧
      D e f ∧ sc_pair Q P P ∧
      (∀ x y z, D x y → D y z → SameRow Q x z) ∧
      (∀ x y z, P x y → P y z → IntrinsicSum Q x z o) ∧
      (∀ A B, sc_pair Q A B → ∀ x y z t, D x y → A x z → A y t → D z t) ∧
      (∀ x y u v, D x u → D y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o u v a) ∧
      (∀ x y u v, P x u → P y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o u v a) ∧
      (∀ x y u v a, D x u → D y v →
        (ap_value Q e o u y a ↔ ap_value Q e o x v a)) ∧
      ∀ x y u v a b, P x u → P y v →
        ap_value Q e o u y a → ap_value Q e o x v b → IntrinsicSum Q a b o := by
  obtain ⟨e,o,f,M,D,P,m⟩ := ixc_frame h
  have w := ixc_restore m
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,p,ei,ii,nj,je,_,ne,ij,neg,_,_,ji,twice,_⟩ := an_quarter w en
  refine ⟨e,o,f,M,ixc_swap Q e o f,i,n,?_,en,ii,ixc_axis m am_one_left,
    p,fun _ _ _ => ixc_twice m,twice,fun _ _ h _ _ _ _ => ixc_commute m h,
    fun _ _ _ _ a b _ => ixc_preserve m a b,fun _ _ _ _ a b _ => ixc_unitary w ij ji a b,
    fun _ _ _ _ _ => ixc_adjoint m,fun _ _ _ _ _ _ => ixc_skew w ij neg⟩
  refine ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2.1,w.2.2.2.2.2.2.1,
    ⟨_,_,_,pmv_of p,ei,je,ne⟩,?_⟩
  intro a ra
  rcases w.2.2.2.2.2.2.2.2 a ra with ao|⟨H,J,t,u,v,g,et,ta,eu,tv,uv,close,_⟩
  · exact .inl ao
  exact .inr ⟨H,J,t,u,v,g,et,ta,eu,tv,uv,close,
    ixc_path w (p.1.aligned ei) (sc_double (am_exact w g)) ⟨t,et,ta⟩⟩

#print axioms ixc_path
#print axioms ixc_skew
#print axioms ixc_unitary
#print axioms ixc_values
#print axioms ixc_operators
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
