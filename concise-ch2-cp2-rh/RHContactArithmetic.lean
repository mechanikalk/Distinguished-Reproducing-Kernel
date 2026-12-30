import RHContactUnique

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Re-express a forward change at another point using only contacts.
    All permitted transformations are included. -/
def ByStep (Q : X → X → Prop) (e : X) (M : X → X → Prop) (a x z : X) :=
  (Origin Q a ∧ Contact.Row Q x z) ∨
    ∃ V H G b u v i j t, Bridge Q Q V ∧ V a b ∧ V x u ∧ V z v ∧
      Contact.Paired Q H G ∧ H e b ∧ H i u ∧ M i j ∧ H j t ∧ Contact.Row Q t v

/-- An input and its changed value can both be expressed in any
    paired scale. In that scale a unit increment becomes b. -/
theorem contact_increment (w : rw_marked Q e o f M D P)
    (p : sc_pair Q H G) (eb : H e b) (iu : H i u) (jt : H j t)
    (step : IntrinsicSum Q e i j) : IntrinsicSum Q b u t :=
  ag_distrib w step (am_of p eb eb) (am_of p eb iu) (am_of p eb jt)

/-- Every permitted forward change recovers all sums, including
    changes by a point outside the reference direction. -/
theorem contact_add (h : DirectionTests Q e)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (m : ContactForward Q f M) (fy : M f y) (ye : Q y e) (a x z : X) :
    ByStep Q e M a x z ↔ IntrinsicSum Q a x z := by
  have loop := h.2.1
  obtain ⟨o,_,_,_,_,w⟩ := contact_chart h
  have g := an_group w
  have unit {i j} (ij : M i j) := (contact_translate h rot fe m fy ye i j).mp ⟨j,ij,am_refl⟩
  constructor
  · rintro (⟨blank,row⟩|⟨V,H,G,b,u,v,i,j,t,d,ab,xu,zv,p,eb,iu,ij,jt,tv⟩)
    · exact (ag_rows w am_refl am_refl row).mp (g.reversible.toProbeSum.zero blank x).1
    have bt := contact_increment w (repeat_paired.mp p) eb iu jt (unit ij)
    exact push_sum d.flip ab xu zv ((ag_rows w am_refl am_refl tv).mp bt)
  intro ax
  obtain ⟨b,V,d,ab,ea⟩ := rs_turns w (ra_origin w) a
  rcases contact_reach w.1 loop h.2.2.1 ea with blank|⟨H,G,p,eb⟩
  · have za := (d.origin ab).mpr blank
    exact .inl ⟨za,g.single (g.reversible.toProbeSum.zero za x).1 ax⟩
  obtain ⟨u,xu⟩ := d.left x
  obtain ⟨v,zv⟩ := d.left z
  obtain ⟨i,iu⟩ := p.1.2.1 u
  obtain ⟨j,ij⟩ := m.1 i
  obtain ⟨t,jt⟩ := p.1.1 j
  have bt := contact_increment w p eb iu jt (unit ij)
  exact .inr ⟨V,H,G,b,u,v,i,j,t,d,ab,xu,zv,repeat_paired.mpr p,eb,iu,ij,jt,
    g.single bt (push_sum d ab xu zv ax)⟩

/-- Multiplication by a scalar is the paired change with the indicated
    first image. Blank input and output give the zero branch. -/
theorem contact_multiply (h : DirectionTests Q e) (zero : Origin Q o) (a x z : X) :
    am_mul Q e o a x z ↔ (Origin Q a ∧ Origin Q z) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x z := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  constructor
  · rintro (⟨ao,zo⟩|⟨H,G,p,ea,xz⟩)
    · exact .inl ⟨fun t h => zero t ((ao t).mp h),fun t h => zero t ((zo t).mp h)⟩
    exact .inr ⟨H,G,repeat_paired.mpr (am_exact w p),ea,xz⟩
  rintro (⟨za,zz⟩|⟨H,G,p,ea,xz⟩)
  · have row {u} (zu : Origin Q u) : SameRow Q u o := fun t =>
      ⟨fun h => (zu t h).elim,fun h => (zero t h).elim⟩
    exact .inl ⟨row za,row zz⟩
  exact am_of (repeat_paired.mp p) ea xz

#print axioms ByStep
#print axioms contact_increment
#print axioms contact_add
#print axioms contact_multiply
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
