import ReturnTurnOrbit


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E : Y}
variable {K' L' : Y → Y → Y → Prop}

/-- On different point types, carrying either comparison in all three
    positions is still equivalent to carrying just the chosen unit. -/
theorem tn_across (h : rf_solution Q e K L) (j : rf_solution R E K' L')
    (d : Bridge Q R G) :
    (ir_carry G K K' ↔ G e E) ∧ (ir_carry G L L' ↔ G e E) := by
  have q := rf_exist.mpr ⟨e,K,L,h⟩
  have q' := rf_exist.mpr ⟨E,K',L',j⟩
  have p := po_equivalence.mpr (pj_exist.mp q)
  have p' := po_equivalence.mpr (pj_exist.mp q')
  obtain ⟨s,u,k,l⟩ := (rf_selection q).mp h
  obtain ⟨t,v,k',l'⟩ := (rf_selection q').mp j
  obtain ⟨o,_,m⟩ := (po_units p e).mpr ⟨s,u⟩
  obtain ⟨_,_,n⟩ := (po_units p' E).mpr ⟨t,v⟩
  obtain ⟨x,ox⟩ := d.left o
  obtain ⟨_,ey⟩ := d.left e
  obtain ⟨_,xz⟩ := (gr_exact.mp n).2.1.1.total x
  have c := ex_compare (gr_exact.mp m) (gr_exact.mp n) (po_core_map d)
    ox ey (gr_exact.mp m).2.1.2.1 xz
  have both (sign : Bool) {U : X → X → X → Prop} {V : Y → Y → Y → Prop}
      (r : Agree U (Dual Q e sign)) (w : Agree V (Dual R E sign)) :
      ir_carry G U V ↔ G e E := by
    constructor
    · intro carry
      apply c.1.mp
      apply (c.2 sign).mpr
      intro i j k b f g di dj dk
      exact (po_core_dual p e sign i j k).trans ((r i j k).symm.trans
        ((carry di dj dk).trans ((w b f g).trans (po_core_dual p' E sign b f g).symm)))
    intro ea _ _ _ _ _ _ dx dy dz
    exact (r _ _ _).trans ((ir_carry_dual s t d ea sign dx dy dz).trans (w _ _ _).symm)
  exact ⟨both true k k',both false l l'⟩

/-- It suffices to compare the incidence read from the compact tables. -/
theorem tn_across_compact (h : rf_solution Q e K L) (j : rf_solution R E K' L')
    (d : Bridge (Links K) (Links K') G) :
    (ir_carry G K K' ↔ G e E) ∧ (ir_carry G L L' ↔ G e E) :=
  tn_across (rf_again h).1 (rf_again j).1 d

/-- The reciprocal tables give the same test. -/
theorem tn_across_partner (h : rf_solution Q e K L) (j : rf_solution R E K' L')
    (d : Bridge (Links L) (Links L') G) :
    (ir_carry G K K' ↔ G e E) ∧ (ir_carry G L L' ↔ G e E) :=
  tn_across (rf_again h).2.1 (rf_again j).2.1 d

/-- An arbitrary incidence correspondence can be followed by a symmetry
    of its target to match the units, operations and both signed tables. -/
theorem tn_align (h : rf_solution Q e K L) (j : rf_solution R E K' L')
    (d : Bridge Q R G) :
    ∃ T, Bridge R R T ∧
      let H := fun x z => ∃ y, G x y ∧ T y z
      Bridge Q R H ∧ H e E ∧ ir_carry_ops H Q R e E ∧ ir_carry H K K' ∧ ir_carry H L L' := by
  have q' := rf_exist.mpr ⟨E,K',L',j⟩
  have p' := po_equivalence.mpr (pj_exist.mp q')
  obtain ⟨s,u,_⟩ := (rf_selection (rf_exist.mpr ⟨e,K,L,h⟩)).mp h
  obtain ⟨t,v,_⟩ := (rf_selection q').mp j
  obtain ⟨x,ex⟩ := d.left e
  have r : po_unit_row R x := u.imp (d.edge ex ex).mp (((po_other_map d).edge ex ex).mp)
  obtain ⟨T,b,xt⟩ := ((po_orbit p').2 x E r).mp v
  let H := fun x z => ∃ y, G x y ∧ T y z
  have c : Bridge Q R H := by
    constructor
    · intro i
      obtain ⟨y,iy⟩ := d.left i
      obtain ⟨z,yz⟩ := b.left y
      exact ⟨z,y,iy,yz⟩
    · intro z
      obtain ⟨y,yz⟩ := b.right z
      obtain ⟨i,iy⟩ := d.right y
      exact ⟨i,y,iy,yz⟩
    rintro _ _ _ _ ⟨_,a,f⟩ ⟨_,k,l⟩
    exact (d.edge a k).trans (b.edge f l)
  have ea : H e E := ⟨x,ex,xt⟩
  have g := tn_across h j c
  exact ⟨T,b,c,ea,ir_carry_operations s t c ea,g.1.mpr ea,g.2.mpr ea⟩

#print axioms tn_across
#print axioms tn_across_compact
#print axioms tn_across_partner
#print axioms tn_align
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
