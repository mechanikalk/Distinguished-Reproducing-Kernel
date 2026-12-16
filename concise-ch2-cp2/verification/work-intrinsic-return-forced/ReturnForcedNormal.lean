import ReturnForcedExchange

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

variable {U V A B : X → X → Prop}

/-- Two paired motions agreeing on a live row agree on every row. -/
theorem fj_normal_unique (g : fj_base Q e o M) (p : sc_pair Q U V) (q : sc_pair Q A B)
    (na : ¬ Origin Q a) (ab : U a b) (ac : A a c) (eq : SameRow Q b c)
    (xy : U x y) (xz : A x z) : SameRow Q y z := by
  obtain ⟨d,dc⟩ := p.1.2.1 c
  obtain ⟨w,wz⟩ := p.1.2.1 z
  obtain ⟨r,oo⟩ := fj_pair g (sc_join q (rb_shift_back p))
  have fixed : SameRow Q a d := (ge_rows p ab dc).mpr eq
  exact (ge_rows p xy wz).mp (fj_centred g r oo na ⟨c,ac,dc⟩ fixed
    (show Chain A (fun u v => U v u) x w from ⟨z,xz,wz⟩))

/-- If one live pair is interchanged, the motion can be read backwards
    at every point, without selecting representatives of rows. -/
theorem fj_normal_back (g : fj_base Q e o M) (p : sc_pair Q U V)
    (na : ¬ Origin Q a) (ab : U a b) (ba : U b a) :
    sc_pair Q (fun x y => U x y ∨ U y x) V := by
  refine ⟨⟨fun _ => (p.1.1 _).imp (fun _ => Or.inl),
    fun _ => (p.1.2.1 _).imp (fun _ => Or.inl),?_⟩,p.2.1,?_⟩
  · rintro x y (xy|yx) k
    · exact p.1.2.2 xy k
    exact (p.1.2.2 yx k).symm
  rintro x y u v (xu|ux) yv
  · exact p.2.2 xu yv
  obtain ⟨t,xt⟩ := p.1.1 x
  exact (p.2.2 xt yv).trans
    (fj_normal_unique g p (rb_shift_back p) na ab ba (fun _ => Iff.rfl) xt ux v)

/-- An involution either fixes every row or sends the tested point
    to an additive opposite. -/
theorem fj_normal_alternative (g : fj_base Q e o M) (p : sc_pair Q U V)
    (ij : U i j) (ji : U j i) :
    (∀ x y, U x y → SameRow Q x y) ∨ IntrinsicSum Q i j o := by
  have l := fj_addition g
  obtain ⟨s,sum⟩ := l.reversible.total i j
  rcases (fj_classify g s).2 with eq|⟨k,sk⟩
  · exact .inr (eq ▸ sum)
  obtain ⟨w,sw⟩ := p.1.1 s
  have fixed := l.comm sum (fj_linear g p ij ji sw sum)
  obtain ⟨r,oo⟩ := fj_pair g p
  exact .inl fun _ _ xy => fj_centred g r oo (fun z => z k sk) sw fixed xy

/-- Pull a contact back along an ordinary incidence symmetry. The same
    paired action still makes the contact, even though the symmetry
    need not commute with all the other paired actions. -/
theorem fj_normal_transfer (g : fj_base Q e o M) (d : Bridge Q Q D)
    (ia : D i a) (p : sc_pair Q U V) (ab : U a b) (ba : U b a)
    (hit : Q a b) (ij : U i j) : Q i j := by
  have na : ¬ Origin Q a := fun h => h b hit
  obtain ⟨c,cb⟩ := d.right b
  have hc : Q i c := (d.edge ia cb).mpr hit
  have pp := fj_normal_back g p na ab ba
  rcases fj_normal_alternative g pp (i:=i) (j:=j) (.inl ij) (.inr ij) with all|neg
  · have aa := (all a b (.inl ab) a).mpr (g.1 _ _ hit)
    exact g.1 _ _ ((all i j (.inl ij) i).mp ((d.edge ia ia).mpr aa))
  have q := ir_pair d.flip p
  have ic : ir_push (Reverse D) U i c := ⟨a,b,ia,cb,ab⟩
  have ci : ir_push (Reverse D) U c i := ⟨b,a,cb,ia,ba⟩
  rcases fj_sign g q ic ci hc with ii|neg'
  · have aa := (d.edge ia ia).mp ii
    have eq := ge_touch (p.1.aligned ab) aa (g.1 _ _ hit)
    obtain ⟨r,oo⟩ := fj_pair g p
    exact g.1 _ _ ((fj_centred g r oo na ab eq ij i).mp ii)
  exact g.1 _ _ (((fj_addition g).cancel neg' neg (fun _ => Iff.rfl) i).mp (g.1 _ _ hc))

/-- An ordinary isometry carrying the normalized point back to a
    second point suffices to match their entire scalar contact tests. -/
theorem fj_normal_test (g : fj_base Q e o M) (d : Bridge Q Q D)
    (ia : D i a) (p : sc_pair Q U V) (ab : U a b) (ba : U b a)
    (hit : Q a b) (q : sc_pair Q A B) (ax : A a x) (iy : A i y) :
    Q a x ↔ Q i y := by
  obtain ⟨j,ij⟩ := p.1.1 i
  have hj := fj_normal_transfer g d ia p ab ba hit ij
  constructor
  · intro h
    have eq := ge_touch (ge_same_direction p q ab ax) (g.1 _ _ hit) (g.1 _ _ h)
    have row := fj_normal_unique g p q (fun z => z b hit) ab ax eq ij iy
    exact g.1 _ _ ((row i).mp (g.1 _ _ hj))
  intro h
  have eq := ge_touch (ge_same_direction p q ij iy) (g.1 _ _ hj) (g.1 _ _ h)
  have row := fj_normal_unique g p q (fun z => z j hj) ij iy eq ab ax
  exact g.1 _ _ ((row a).mp (g.1 _ _ hit))

/-- Recover perpendicular points with matching scalar contact tests.
    No crossed turn or global choice of point representatives is used. -/
theorem fj_normal (g : fj_base Q e o M) :
    ∃ a i, Radial Q e a ∧ ¬ Origin Q a ∧ ¬ Origin Q i ∧ sx_quiet Q e i ∧
      sx_quiet Q a i ∧ ∀ {U V : X → X → Prop} {x y : X},
        sc_pair Q U V → U a x → U i y → (Q a x ↔ Q i y) := by
  obtain ⟨a,b,A,B,ra,p,ab,ba,hit⟩ := fj_exchange g
  obtain ⟨f,nf,ef⟩ := fj_quiet g
  obtain ⟨z,D,d,fz,ez⟩ := g.2.2.2.1 f
  obtain ⟨i,ia⟩ := d.right a
  have na : ¬ Origin Q a := fun h => h b hit
  have ni : ¬ Origin Q i := fun h => na ((d.origin ia).mp h)
  have ne := ex_live_e g.1 g.2.1
  have nz : ¬ Origin Q z := fun h => nf ((d.origin fz).mpr h)
  have fi := (ir_aligned d fz ia).mpr
    (fj_swap_line g ne nz (total_aligned_flip ez) ⟨a,ra,fun _ => Iff.rfl⟩)
  have zero := (fj_origin g).1
  have fe := fj_reverse g nf ef
  have base : Same Q f o e :=
    fun t rt => ⟨fun h => (zero t h).elim,fun h => (fe t rt h).elim⟩
  have same := (fj_four_change g nf ni fi o e).mpr base
  have ei := fj_reverse g ne (x:=i) (fun t rt h => zero t ((same t rt).mpr h))
  have ei0 : Same Q e o i :=
    fun t rt => ⟨fun h => (zero t h).elim,fun h => (ei t rt h).elim⟩
  have ai := (fj_four_change g ne na ⟨_,ra,fun _ => Iff.rfl⟩ o i).mpr ei0
  exact ⟨a,i,ra,na,ni,ei,fun t rt h => zero t ((ai t rt).mpr h),
    fun q ax iy => fj_normal_test g d ia p ab ba hit q ax iy⟩

#print axioms fj_normal_unique
#print axioms fj_normal_back
#print axioms fj_normal_alternative
#print axioms fj_normal_transfer
#print axioms fj_normal_test
#print axioms fj_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
