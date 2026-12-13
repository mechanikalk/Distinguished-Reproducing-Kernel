import NativeAntipodeNorms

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

def NormsCentral (Q : X → X → Prop) (e f : X) :=
  ∀ {a b c u z}, Adjoint Q e f a c → Times Q e f a c u → Radial Q e b →
    Times Q e f u b z → Times Q e f b u z

def CommutesAt (Q : X → X → Prop) (e f u x : X) :=
  ∃ z, Times Q e f u x z ∧ Times Q e f x u z

variable (p : Spine Q e f o)
include p

theorem commute_reassociate (xy : Times Q e f x y a) (yz : Times Q e f y z b)
    (az : Times Q e f a z c) : Times Q e f x b c := by
  obtain ⟨_,xb⟩ := p.product (product_axes xy).1 (product_axis yz)
  exact (p.mul_assoc xy yz az xb).symm ▸ xb

theorem commute_remainder (s : Plus Q e f x y z)
    (a : CommutesAt Q e f u x) (b : CommutesAt Q e f u z) : CommutesAt Q e f u y := by
  obtain ⟨_,ux,xu⟩ := a
  obtain ⟨_,uz,zu⟩ := b
  have ru := (product_axes ux).1
  have ry := ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1
  obtain ⟨_,uy⟩ := p.product ru ry
  obtain ⟨_,yu⟩ := p.product ry ru
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin
    (p.left_dist s ux uy uz) (p.right_dist s xu yu zu)
  exact ⟨_,uy,eq.symm ▸ yu⟩

theorem commute_factor (nt : ¬ Origin Q t) (td : Times Q e f t d w)
    (ct : CommutesAt Q e f u t) (cw : CommutesAt Q e f u w) : CommutesAt Q e f u d := by
  obtain ⟨_,ut,tu⟩ := ct
  obtain ⟨_,uw,wu⟩ := cw
  have ru := (product_axes ut).1
  have rd := (product_axes td).2
  obtain ⟨_,ud⟩ := p.product ru rd
  obtain ⟨_,du⟩ := p.product rd ru
  have eq := cancel_factor p.incidence.rays nt
    (commute_reassociate p tu ud (p.associate ut td uw)) (commute_reassociate p td du wu)
  exact ⟨_,ud,eq.symm ▸ du⟩

variable (m : NormsCommute Q e f)
include m

/- With u = aa* and ub + t = bu, the identity uN(b) + tb* = N(ba)
makes tb* commute with u. -/
theorem norm_commutator_product (ha : Adjoint Q e f a c) (na : Times Q e f a c u)
    (hb : Adjoint Q e f b d) (ub : Times Q e f u b l) (bu : Times Q e f b u r)
    (delta : Plus Q e f l t r) (td : Times Q e f t d w) : CommutesAt Q e f u w := by
  obtain ⟨_,nb⟩ := p.product hb.radial hb.1
  obtain ⟨_,un⟩ := p.product (product_axis na) (product_axis nb)
  obtain ⟨_,uun⟩ := p.product (product_axis na) (product_axis un)
  have left := p.associate ub nb un
  obtain ⟨_,ba⟩ := p.product hb.radial ha.radial
  obtain ⟨_,cd⟩ := p.product ha.1 hb.1
  obtain ⟨_,nba⟩ := p.product (product_axis ba) (product_axis cd)
  have right := p.associate (p.associate ba na bu) cd nba
  obtain ⟨_,unba⟩ := p.product (product_axis na) (product_axis nba)
  exact commute_remainder p (p.right_dist delta left td right)
    ⟨_,uun,p.associate un (m ha hb na nb un) uun⟩
    ⟨_,unba,m ha (hb.product p ha ba cd) na nba unba⟩

/- Replacing b by b + 1 leaves t unchanged. Subtract tb* from t(b* + 1). -/
theorem norm_commutator (ha : Adjoint Q e f a c) (na : Times Q e f a c u)
    (hb : Adjoint Q e f b d) (ub : Times Q e f u b l) (bu : Times Q e f b u r)
    (delta : Plus Q e f l t r) (td : Times Q e f t d w) : CommutesAt Q e f u t := by
  have ops := Seed.moves p.incidence p.moves
  have ru := product_axis na
  have rt := (product_axes td).1
  obtain ⟨_,be⟩ := ops.sum_exists p.origin hb.radial (.inl rfl)
  obtain ⟨_,de⟩ := ops.sum_exists p.origin hb.1 (.inl rfl)
  obtain ⟨_,ubl⟩ := p.product ru be.1
  obtain ⟨_,bul⟩ := p.product be.1 ru
  obtain ⟨_,tdl⟩ := p.product rt de.1
  have delta' := p.plus_medial (p.left_dist be ub (p.unit_right ru) ubl)
    (ops.plus_zero rt p.origin) delta (ops.plus_zero ru p.origin)
    (p.right_dist be bu (p.unit_left ru) bul)
  exact commute_remainder p (p.left_dist de td (p.unit_right rt) tdl)
    (norm_commutator_product p m ha na hb ub bu delta td)
    (norm_commutator_product p m ha na (hb.add p (adjoint_unit p) be de) ubl bul delta' tdl)

theorem norms_central : NormsCentral Q e f := by
  intro a b c u z ha na rb ub
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,hb⟩ := adjoint_exists p rb
  obtain ⟨_,bu⟩ := p.product rb (product_axis na)
  obtain ⟨_,delta⟩ := ops.solve p.origin (product_axis ub) (product_axis bu)
  have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr delta).2.1
  rcases p.split rt with ht|nt
  · obtain rfl := p.pin ht
    exact (ops.single p.origin delta (ops.plus_zero (product_axis ub) p.origin)) ▸ bu
  obtain ⟨_,td⟩ := p.product rt hb.1
  obtain ⟨_,ud,du⟩ := commute_factor p nt td
    (norm_commutator p m ha na hb ub bu delta td)
    (norm_commutator_product p m ha na hb ub bu delta td)
  have hu := ha.product p (ha.reverse p) na na
  have eq := adjoint_unique p (hu.product p (hb.reverse p) ud bu)
    ((hb.reverse p).product p hu du ub)
  exact eq ▸ bu

#print axioms NormsCentral
#print axioms CommutesAt
#print axioms commute_reassociate
#print axioms commute_remainder
#print axioms commute_factor
#print axioms norm_commutator_product
#print axioms norm_commutator
#print axioms norms_central
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

