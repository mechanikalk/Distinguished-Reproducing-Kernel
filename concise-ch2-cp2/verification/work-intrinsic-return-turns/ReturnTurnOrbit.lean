import ReturnReflexExamples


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

variable {K' L' : X → X → X → Prop}

/-- A symmetry carries either entire table exactly when it carries the unit.
    This holds also for the reciprocal input and for repeated point names. -/
theorem tn_transport (h : rf_solution Q e K L) (j : rf_solution Q a K' L')
    (d : Bridge Q Q D) :
    (ir_carry D K K' ↔ D e a) ∧ (ir_carry D L L' ↔ D e a) := by
  have q := rf_exist.mpr ⟨e,K,L,h⟩
  have p := po_equivalence.mpr (pj_exist.mp q)
  obtain ⟨s,u,k,l⟩ := (rf_selection q).mp h
  obtain ⟨t,v,k',l'⟩ := (rf_selection q).mp j
  obtain ⟨o,_,m⟩ := (po_units p e).mpr ⟨s,u⟩
  obtain ⟨_,_,n⟩ := (po_units p a).mpr ⟨t,v⟩
  obtain ⟨x,ox⟩ := d.left o
  obtain ⟨_,ey⟩ := d.left e
  obtain ⟨_,xz⟩ := (gr_exact.mp n).2.1.1.total x
  have c := ex_compare (gr_exact.mp m) (gr_exact.mp n) ((po_common_group p).mpr d)
    ox ey (gr_exact.mp m).2.1.2.1 xz
  have both (sign : Bool) {U V : X → X → X → Prop}
      (r : Agree U (Dual Q e sign)) (w : Agree V (Dual Q a sign)) :
      ir_carry D U V ↔ D e a := by
    constructor
    · intro carry
      apply c.1.mp
      apply (c.2 sign).mpr
      intro i j k b f g di dj dk
      exact (po_core_dual p e sign i j k).trans ((r i j k).symm.trans
        ((carry di dj dk).trans ((w b f g).trans (po_core_dual p a sign b f g).symm)))
    intro ea _ _ _ _ _ _ dx dy dz
    exact (r _ _ _).trans ((ir_carry_dual s t d ea sign dx dy dz).trans (w _ _ _).symm)
  exact ⟨both true k k',both false l l'⟩

/-- On unchanged names either signed table alone determines the unit. -/
theorem tn_agreement (h : rf_solution Q e K L) (j : rf_solution Q a K' L') :
    (Agree K K' ↔ e=a) ∧ (Agree L L' ↔ e=a) := by
  have c := tn_transport h j (bridge_identity Q)
  have same {U V : X → X → X → Prop} : Agree U V ↔ ir_carry Eq U V := by
    constructor
    · intro g x y z i j k dx dy dz
      cases dx
      cases dy
      cases dz
      exact g x y z
    exact fun g _ _ _ => g rfl rfl rfl
  exact ⟨same.trans c.1,same.trans c.2⟩

/-- The two kernels and the recovered operations move together. -/
theorem tn_orbit (h : rf_solution Q e K L) (j : rf_solution Q a K' L') :
    ∃ D, Bridge Q Q D ∧ D e a ∧ ir_carry_ops D Q Q e a ∧
      ir_carry D K K' ∧ ir_carry D L L' := by
  have q := rf_exist.mpr ⟨e,K,L,h⟩
  have p := po_equivalence.mpr (pj_exist.mp q)
  obtain ⟨s,u,_⟩ := (rf_selection q).mp h
  obtain ⟨t,v,_⟩ := (rf_selection q).mp j
  obtain ⟨D,d,ea⟩ := ((po_orbit p).2 e a u).mp v
  have c := tn_transport h j d
  exact ⟨D,d,ea,ir_carry_operations s t d ea,c.1.mpr ea,c.2.mpr ea⟩

/-- A marked law realizes the two selected tables directly on its own names. -/
theorem tn_direct (h : rf_law Q e o) :
    rf_solution Q e (Dual Q e true) (Dual Q e false) := by
  obtain ⟨_,M,m⟩ := rf_old.mp h
  obtain ⟨s,u⟩ := (po_unit m e).mp ⟨o,M,m⟩
  have q : pj_datum Q := ⟨e,s,X,Q,Eq,e,o,.inl (bridge_identity Q),rfl,
    ev_law_iff.mp (rf_law_iff.mp h)⟩
  exact (rf_selection q).mpr ⟨s,.inr u,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

/-- Reversing the displacement on this same incidence and origin supplies
    another valid mark. The two signed tables both change on fixed names. -/
theorem tn_opposite (h : rf_law Q e o) :
    ∃ a, a≠e ∧ rf_law Q a o ∧ rf_solution Q a (Dual Q a true) (Dual Q a false) ∧
      ¬ Agree (Dual Q e true) (Dual Q a true) ∧ ¬ Agree (Dual Q e false) (Dual Q a false) := by
  obtain ⟨t,_,m⟩ := rf_old.mp h
  obtain ⟨a,N,ne,j,_,_,k,l,_⟩ := tr_opposite t (ex_exact.mp (gr_exact.mp m))
  have h' : rf_law Q a o := rf_old.mpr ⟨t,N,gr_exact.mpr (ex_exact.mpr j)⟩
  exact ⟨a,ne,h',tn_direct h',k,l⟩

/-- The same binary relation admits two complete solutions which disagree
    on each sign and are related by one incidence symmetry. -/
theorem tn_closed :
    ∃ (X : Type) (K L U V : X → X → X → Prop) (e a o : X) (D : X → X → Prop),
      a≠e ∧ rf_law (Links K) e o ∧ rf_law (Links K) a o ∧
      rf_solution (Links K) e K L ∧ rf_solution (Links K) a U V ∧
      ¬ Agree K U ∧ ¬ Agree L V ∧
      Bridge (Links K) (Links K) D ∧ D e a ∧ ir_carry D K U ∧ ir_carry D L V := by
  obtain ⟨X,K,L,e,o,_,h,_,j,_⟩ := rf_closed
  obtain ⟨a,ne,h',j',_⟩ := tn_opposite h
  obtain ⟨D,d,ea,_,u,v⟩ := tn_orbit j j'
  have c := tn_agreement j j'
  exact ⟨X,K,L,_,_,e,a,o,D,ne,h,h',j,j',fun k => ne (c.1.mp k).symm,
    fun l => ne (c.2.mp l).symm,d,ea,u,v⟩

#print axioms tn_transport
#print axioms tn_agreement
#print axioms tn_orbit
#print axioms tn_direct
#print axioms tn_opposite
#print axioms tn_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
