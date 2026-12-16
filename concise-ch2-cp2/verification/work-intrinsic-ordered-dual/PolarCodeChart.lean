import PolarCodeLaws

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw Rows
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open RowsSpan

/-- The two marked columns distinguish exactly the incidence rows. -/
theorem polar_code_rows (p : Spine Q e f o) (x y : X) :
    let G := polar_code_gram p
    SameRow Q x y ↔ polar_code_eq (G x e) (G y e) ∧ polar_code_eq (G x f) (G y f) := by
  intro G
  have atMark (z : X) : polar_code_eq (G x z) (G y z) ↔
      ∃ t, Projective.pairing Q e x z t ∧ Projective.pairing Q e y z t := by
    constructor
    · rintro ⟨_,a,b⟩
      exact ⟨_,(polar_code_gram_read p x z).mp a,(polar_code_gram_read p y z).mp b⟩
    rintro ⟨_,a,b⟩
    exact ⟨_,(polar_code_gram_read p x z).mpr a,(polar_code_gram_read p y z).mpr b⟩
  refine (rows_span_two_columns p).trans ⟨fun h => ⟨(atMark e).mpr (h e (.inl rfl)),
    (atMark f).mpr (h f (.inr rfl))⟩,?_⟩
  rintro ⟨a,b⟩ z (rfl|rfl)
  · exact (atMark _).mp a
  exact (atMark _).mp b

theorem polar_code_onto (p : Spine Q e f o) (A B : polar_code_carrier Q e) :
    ∃ x, polar_code_eq (polar_code_gram p x e) A ∧ polar_code_eq (polar_code_gram p x f) B := by
  obtain ⟨_,ra,a,_⟩ := A.property
  obtain ⟨_,rb,b,_⟩ := B.property
  obtain ⟨x,g⟩ := p.incidence.make p.moves ra rb
  obtain ⟨xe,xf⟩ := SymmetryTest.frame_pairings p g
  exact ⟨x,⟨_,(polar_code_gram_read p x e).mpr xe,a⟩,⟨_,(polar_code_gram_read p x f).mpr xf,b⟩⟩

theorem polar_code_formula (p : Spine Q e f o) (x y : X) :
    let G := polar_code_gram p
    let coord := fun z => polar_code_mul p (G x z) (polar_code_star p (G y z))
    polar_code_eq (G x y) (polar_code_add p (coord e) (coord f)) := by
  intro G coord
  obtain ⟨_,_,g⟩ := p.cover x
  obtain ⟨_,_,j⟩ := p.cover y
  obtain ⟨xe,xf⟩ := SymmetryTest.frame_pairings p g
  obtain ⟨ye,yf⟩ := SymmetryTest.frame_pairings p j
  obtain ⟨i,di⟩ := adjoint_exists p j.1
  obtain ⟨t,dt⟩ := adjoint_exists p j.2.1
  obtain ⟨m,mi⟩ := p.product g.1 di.1
  obtain ⟨n,nt⟩ := p.product g.2.1 dt.1
  obtain ⟨w,plus⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis mi) (product_axis nt)
  have u := (polar_code_star_read p ((polar_code_gram_read p y e).mpr ye)).mpr di
  have v := (polar_code_star_read p ((polar_code_gram_read p y f).mpr yf)).mpr dt
  have a := (polar_code_mul_read p ((polar_code_gram_read p x e).mpr xe) u).mpr mi
  have b := (polar_code_mul_read p ((polar_code_gram_read p x f).mpr xf) v).mpr nt
  exact ⟨w,(polar_code_gram_read p x y).mpr (pair_grid p g j di dt mi nt plus),
    (polar_code_add_read p a b).mpr plus⟩

/-- The coded Gram table satisfies the complete link, Hermitian,
    and simultaneous row span tests over its own scalar carrier. -/
theorem polar_code_table (r : ReturnsAt K e f o) :
    let p := r.spine
    let G := polar_code_gram p
    (∀ x y, K x y o ↔ polar_code_eq (G x y) (polar_code_neg p (polar_code_one (Links K) e))) ∧
    (∀ x y, polar_code_eq (polar_code_star p (G x y)) (G y x)) ∧
    (∀ x y A B, ∃ w, ∀ z, polar_code_eq (G w z)
      (polar_code_add p (polar_code_mul p A (G x z)) (polar_code_mul p B (G y z)))) := by
  intro p G
  have anc := (Release.geometry r).2.1
  refine ⟨?_,?_,?_⟩
  · intro x y
    obtain ⟨z,rz,h,_⟩ := pair_value p x y
    have read := (polar_code_gram_read p x y).mpr h
    have neg := polar_code_neg_read (y:=z) p (polar_code_one_read (Links K) e)
    refine (RayCycle.compact_link r).trans ((pair_hit p h).trans
      ((anchor_edge p.incidence p.moves anc rz).trans ?_))
    constructor
    · rintro ⟨w,ow,t⟩
      obtain rfl := p.pin ow
      exact ⟨_,read,neg.mpr t⟩
    rintro ⟨_,a,b⟩
    exact ⟨_,p.origin,neg.mp (polar_code_unique a read ▸ b)⟩
  · intro x y
    obtain ⟨_,_,u,_⟩ := pair_value p x y
    obtain ⟨_,_,v,_⟩ := pair_value p y x
    exact ⟨_,(polar_code_star_read p ((polar_code_gram_read p x y).mpr u)).mpr
      (pair_hermitian p u v),(polar_code_gram_read p y x).mpr v⟩
  intro x y A B
  obtain ⟨_,ra,a,_⟩ := A.property
  obtain ⟨_,rb,b,_⟩ := B.property
  obtain ⟨w,read⟩ := rows_span_total r ra rb x y
  refine ⟨w,fun z => ?_⟩
  obtain ⟨_,_,wz,_⟩ := pair_value p w z
  obtain ⟨_,_,_,_,xz,yz,m,n,s⟩ := (read z _).mp wz
  have u := (polar_code_mul_read p a ((polar_code_gram_read p x z).mpr xz)).mpr m
  have v := (polar_code_mul_read p b ((polar_code_gram_read p y z).mpr yz)).mpr n
  exact ⟨_,(polar_code_gram_read p w z).mpr wz,(polar_code_add_read p u v).mpr s⟩

#print axioms polar_code_rows
#print axioms polar_code_onto
#print axioms polar_code_formula
#print axioms polar_code_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
