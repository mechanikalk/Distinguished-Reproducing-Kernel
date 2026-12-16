import ExtendCut

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open NativeIncidenceDiagram (IntegerTerm PointNear)

/- An incident partner has reciprocal norm. A finite bound on either
   endpoint is equivalent to a witnessed gap for the other. -/
theorem reciprocal_bound (p : Spine Q e f o) (anc : Anchor Q e)
    (m : Mobile Q e f i) (loc : ∀ z, SquareValue Q e f z → Located Q e z)
    (nx : NormGraph Q e f x u) (ny : NormGraph Q e f y v) (uv : Times Q e f u v e) :
    Continuity.Finite Q e f x ↔ ∃ b, Positive Q e b ∧ ¬Bound Q e f y b := by
  have c : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
  have su := norm_represented p anc ⟨_,nx⟩
  have sv := norm_represented p anc ⟨_,ny⟩
  constructor
  · rintro ⟨a,pa,bx⟩
    obtain ⟨d,ad⟩ := m.panel.moves.sum_exists p.origin (pos_axis m pa) (pos_axis m pa)
    have pd := pos_add m pa pa ad
    obtain ⟨t,pt,dt⟩ := pos_div m pd (pos_unit m)
    refine ⟨t,pt,fun tiny => ?_⟩
    have du := norm_reverse_inverse p c su (norm_represented p anc (pos_rep m pd)) uv dt
      (norm_bound_le p anc ny tiny)
    have strict := norm_strict_right p anc (norm_bound_le p anc nx bx) (norm_pos_step p anc m pa ad)
    exact strict.2 (norm_antisymm p ((norm_test p anc _ _).mp strict.1) du)
  rintro ⟨b,pb,big⟩
  obtain ⟨_,ph,h2⟩ := pos_half m pb
  rcases loc _ sv _ _ _ ph ph ((m.panel.plus_iff _ _ _).mpr h2) with high|low
  · obtain ⟨_,pq,hq⟩ := pos_div m ph (pos_unit m)
    have le := norm_reverse_inverse p c (norm_represented p anc (pos_rep m pq)) su
      (c hq) uv ((norm_test p anc _ _).mp high.1)
    exact ⟨_,pq,bound_of_norm_le p anc nx le⟩
  exact False.elim (big (bound_of_norm_le p anc ny ((norm_test p anc _ _).mp low.1)))

/- Coverage may exhibit the point itself or its incident partner.
   In either case the finite-bound question has a Boolean search. -/
theorem finite_bits (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i) (sep : Continuity.Separated Q e f)
    (cov : Basis.Coverage Q e i) (loc : ∀ z, SquareValue Q e f z → Located Q e z)
    (rx : Radial Q e x) :
    ∃ bits : Nat → Bool, ¬ (∀ n, bits n=false) ∧
      ((∃ n, bits n=true) ↔ Continuity.Finite Q e f x) := by
  have yes (fx : Continuity.Finite Q e f x) :
      ∃ bits : Nat → Bool, ¬ (∀ n, bits n=false) ∧
        ((∃ n, bits n=true) ↔ Continuity.Finite Q e f x) :=
    ⟨fun _ => true,fun h => Bool.noConfusion (h 0),fun _ => fx,fun _ => ⟨0,rfl⟩⟩
  rcases p.split rx with zero|live
  · exact yes ⟨_,pos_unit m,bound_zero m zero (pos_unit m)⟩
  obtain ⟨u,nx⟩ := Basis.norm_axis m.panel rx
  obtain ⟨y,v,edge,ny,uv⟩ := norm_reciprocal_edge p anc m nx live
  rcases cov x y rx (norm_input ny) edge with vx|vy
  · exact yes (norm_visit_finite m h.turning vx)
  obtain ⟨bits,all,hit⟩ := visit_bits h p anc m sep vy
  exact ⟨bits,fun g => (all.mp g) x (p.symmetric edge),
    hit.trans (reciprocal_bound p anc m loc nx ny uv).symm⟩

theorem square_bits (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (two : TwoRows F e o) :
    let P := Links (Entries F)
    ∀ x, SquareValue P e f x → ∃ bits : Nat → Bool, ¬ (∀ n, bits n=false) ∧
      ((∃ n, bits n=true) ↔ ∃ t, Positive P e t ∧ NormBelow P e f x t) := by
  intro P x sx
  have d := r.source.diagonal.tests
  have p := r.spine
  have ft := flag_tests d
  have fp := flag_spine p
  have anc := ft.1.geometry.anchor
  have s := two_cover F r two
  have sep := (unit_alone_iff d).mp ((germ_iff r).mp ((rows_iff_invariant F r).mp s).2.1)
  have cov := OrbitTest.row_cover F r s
  have m0 := twin_mobile ft (flag_twin d)
  obtain ⟨i,gi⟩ := cover_generator m0 cov
  have turn := (generator_iff m0).mp gi
  have h : Basis.Basic (FlagPlane P e f) (east p) (north p) i :=
    ⟨turn.panel,Polar.no_return fp anc,turn.turn⟩
  have m := on_turn m0 turn
  have loc := (norm_recover ft (flag_twin d) cov).2.1.1
  have lft := flag_lift p
  obtain ⟨v,rfl⟩ := lft.onto x
  obtain ⟨u,w,ad,mul⟩ := sx
  obtain ⟨a,rfl⟩ := lft.onto u
  obtain ⟨b,rfl⟩ := lft.onto w
  have ax := (lft.adjoint p (a:=east p) (b:=north p) rfl rfl).mpr ad
  have nw : NormGraph (FlagPlane P e f) (east p) (north p) b v :=
    ⟨a,adjoint_conjugate fp anc (ax.reverse fp),(lft.times p rfl rfl).mpr mul⟩
  obtain ⟨bits,all,hit⟩ := finite_bits h fp anc m sep ((cover_iff m turn).mp cov) loc ax.1
  refine ⟨bits,all,hit.trans ?_⟩
  have pos := lift_positive_iff lft p (ae:=east p) rfl
  constructor
  · rintro ⟨c,pc,bc⟩
    obtain ⟨z,⟨_,_,star,prod⟩,add⟩ := norm_bound_le fp anc nw bc
    exact ⟨_,(pos c).mp pc,z.point,
      ⟨_,_,(lft.adjoint p rfl rfl).mp star,(lft.times p rfl rfl).mp prod⟩,
      (lft.plus p rfl rfl).mp add⟩
  rintro ⟨t,pt,z,⟨u,w,star,prod⟩,add⟩
  obtain ⟨c,rfl⟩ := lft.onto t
  obtain ⟨g,rfl⟩ := lft.onto z
  obtain ⟨l,rfl⟩ := lft.onto u
  obtain ⟨q,rfl⟩ := lft.onto w
  exact ⟨_,(pos c).mpr pt,bound_of_norm_le fp anc nw
    ⟨g,⟨_,_,(lft.adjoint p rfl rfl).mpr star,(lft.times p rfl rfl).mpr prod⟩,
      (lft.plus p rfl rfl).mpr add⟩⟩

#print axioms reciprocal_bound
#print axioms finite_bits
#print axioms square_bits
end ExtensionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
