import ReturnFrameSum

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

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Suppose two parallel motions agree at zero and have a second
    common output. If its two preimages have a common contact, the
    motions agree everywhere. There is no pinning of names off axis. -/
theorem cf_rigid_contact (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (r : Generation.Parallel Q T) (oa : P o a) (oa' : T o a)
    (xb : P x b) (yb : T y b) (xt : Q x t) (yt : Q y t)
    (zu : P z u) (zv : T z v) : SameRow Q u v := by
  have j := parallel_join p r
  obtain ⟨i,xi,row⟩ := cf_aligned g j ⟨a,oa,oa'⟩ (x:=x) (y:=y) ⟨b,xb,yb⟩
  obtain rfl := xi.resolve_right (fun miss => miss ⟨t,xt,(row t).mpr yt⟩)
  obtain ⟨w,wu⟩ := r.onto u
  have zw := cf_centred g j ⟨a,oa,oa'⟩ (fun h => h t xt) (a:=x) (b:=y)
    ⟨b,xb,yb⟩ row (x:=z) (y:=w) ⟨u,zu,wu⟩
  exact dc_parallel_row g.1 r wu zv (fun k => (zw k).symm)

/-- Every centred parallel motion is already the first component of a
    paired motion. No action on columns is supplied. -/
theorem cf_rigid_pair (g : cf_seed Q e o M) (p : Generation.Parallel Q P)
    (oo : P o o) : ∃ V, sc_pair Q P V := by
  have live := ex_live_e g.1 g.2.1
  have z := (cf_empty g).1
  obtain ⟨a,ea⟩ := p.total e
  have ra := ct_aligned (fun (h : e=o) => live (h.symm ▸ z)) g.2.2.1 (cf_aligned g p oo ea)
  obtain ⟨⟨U,V,d,ua⟩,_⟩ := (g.2.2.1.2 a ra).resolve_left
    (fun h => live ((cf_live g p oo ea).mpr (h.symm ▸ z)))
  obtain ⟨r,ro⟩ := cf_pair g d
  obtain ⟨k,ek⟩ := ((cf_classify g e).2).resolve_left (fun eq => live (eq.symm ▸ z))
  have cmp {x y t} (xy : P x y) (xt : U x t) : SameRow Q y t :=
    cf_rigid_contact g p r oo ro ea ua ek ek xy xt
  refine ⟨V,⟨p.total,p.onto,?_⟩,d.2.1,?_⟩
  · intro x y xy k
    obtain ⟨t,xt⟩ := d.1.1 x
    exact (d.1.2.2 xt k).trans (fc_aligned (cmp xy xt)).symm
  intro x y u v xu yv
  obtain ⟨t,xt⟩ := d.1.1 x
  exact (d.2.2 xt yv).trans (cmp xu xt v).symm

/-- Zero has one name. Commutativity on rows thus reverses an
    opposite exactly, even when the other points have repeated names. -/
theorem cf_neg_symm (g : cf_seed Q e o M) (xy : po_neg Q o x y) : po_neg Q o y x := by
  have l := cf_addition g
  obtain ⟨z,yx⟩ := l.reversible.total y x
  have z0 := (cf_classify g z).1.mp (fun t h => l.origin t ((l.comm xy yx t).mpr h))
  exact z0 ▸ yx

theorem cf_neg_parallel (g : cf_seed Q e o M) :
    Generation.Parallel Q (po_neg Q o) ∧ po_neg Q o o o := by
  have l := cf_addition g
  have r := l.reversible
  refine ⟨⟨fun x => r.onto x o,fun y => (r.onto y o).imp fun _ => cf_neg_symm g,?_⟩,
    (r.zero l.origin o).1⟩
  intro k x y u v nk xu yv
  have step {a b c d : X} (ac : po_neg Q o a c) (bd : po_neg Q o b d)
      (s : Same Q k a b) : Same Q k c d := by
    obtain ⟨w,ad⟩ := r.total a d
    exact r.back nk ac ad (r.compatible nk (flip s) ident bd ad)
  exact ⟨step xu yv,step (cf_neg_symm g xu) (cf_neg_symm g yv)⟩

/-- The other component can also be read backwards. The union with
    its reverse keeps both outputs available on their original names. -/
theorem cf_neg_partner (g : cf_seed Q e o M) :
    ∃ V, sc_pair Q V (po_neg Q o) ∧ ∀ {x y}, V x y → V y x := by
  obtain ⟨p,oo⟩ := cf_neg_parallel g
  obtain ⟨V,v⟩ := cf_rigid_pair g p oo
  have d := sc_swap g.1 v
  refine ⟨fun x y => V x y ∨ V y x,⟨⟨?_,?_,?_⟩,d.2.1,?_⟩,fun h => h.elim Or.inr Or.inl⟩
  · exact fun x => (d.1.1 x).imp fun _ => Or.inl
  · exact fun y => (d.1.2.1 y).imp fun _ => Or.inl
  · rintro x y (xy|yx) k
    · exact d.1.2.2 xy k
    exact (d.1.2.2 yx k).symm
  rintro x y u v (xu|ux) yv
  · exact d.2.2 xu yv
  exact (d.2.2 ux (cf_neg_symm g yv)).symm

/-- An interchange fixes the sum of its endpoints. If this is a live
    row, the entire action is stationary and so is its paired action. -/
theorem cf_neg_equal (g : cf_seed Q e o M) (d : sc_pair Q V (po_neg Q o))
    (xy : V x y) (yx : V y x) (xz : po_neg Q o x z) : SameRow Q y z := by
  have l := cf_addition g
  obtain ⟨s,sum⟩ := l.reversible.total x y
  rcases (cf_classify g s).2 with eq|⟨k,sk⟩
  · subst s
    exact l.cancel sum xz (fun _ => Iff.rfl)
  obtain ⟨w,sw⟩ := d.1.1 s
  have fixed := l.comm sum (cf_linear g d xy yx sw sum)
  obtain ⟨p,oo⟩ := cf_pair g d
  have all {i j : X} (ij : V i j) : SameRow Q i j :=
    cf_centred g p oo (fun h => h k sk) sw fixed ij
  intro t
  obtain ⟨u,ut⟩ := p.onto t
  have xt : Q x t ↔ Q z t := by
    have tx := (all ut x).symm.trans (d.2.2 ut xz)
    exact ⟨fun h => g.1 _ _ (tx.mp (g.1 _ _ h)),fun h => g.1 _ _ (tx.mpr (g.1 _ _ h))⟩
  exact (all xy t).symm.trans xt

/-- The opposite on the two ends of each incidence is the same
    intrinsic relation. The base may still have a stationary point. -/
theorem cf_opposite (g : cf_seed Q e o M) : po_map Q o := by
  obtain ⟨V,d,rev⟩ := cf_neg_partner g
  refine ⟨⟨d.2.1,d.2.1,?_⟩,fun h => cf_neg_symm g h⟩
  intro x y u v xu yv
  obtain ⟨t,xt⟩ := d.1.1 x
  exact (d.2.2 xt yv).trans (cf_neg_equal g d xt (rev xt) xu v)

/-- The intrinsic addition just derived supplies a parallel motion with
    no stationary row. This claim needs only that the increment is live. -/
theorem cf_translate (g : cf_seed Q e o M) (na : ¬ Origin Q a) :
    Generation.Parallel Q (IntrinsicSum Q a) ∧ IntrinsicSum Q a o a ∧
    ∀ x y, IntrinsicSum Q a x y → ¬ SameRow Q x y := by
  have law := cf_addition g
  have r := law.reversible
  refine ⟨⟨r.total a,r.onto a,fun n l h =>
    ⟨fun t => r.compatible n ident t l h,r.back n l h⟩⟩,(r.zero law.origin a).2,?_⟩
  intro x y sum row
  obtain ⟨v,vx⟩ := r.total x a
  have same := law.cancel vx (r.zero law.origin x).2
    (fun t => (law.comm vx sum t).trans (row t).symm)
  exact na (fun t h => law.origin t ((same t).mp h))

#print axioms cf_rigid_contact
#print axioms cf_rigid_pair
#print axioms cf_neg_symm
#print axioms cf_neg_parallel
#print axioms cf_neg_partner
#print axioms cf_neg_equal
#print axioms cf_opposite
#print axioms cf_translate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
