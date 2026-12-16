import RelationalTranslate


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

local notation "L" => Links K

theorem rl_orient (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (sweep : RawOrient K e) : Orient K e := by
  intro x
  obtain ⟨y,U,j,xy,a⟩ := sweep x
  exact ⟨y,⟨U,rl_motion g part j,xy⟩,a⟩

/-- A move taking the transverse mark into the first pencil
    also supplies a move back. Its second image is forced by
    silence on the perpendicular pencil. -/
theorem rl_setup (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ne : ¬ Origin L e) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (rot : RawOrient K e) :
    ∃ i D, Partner K f i ∧ se_setup K e i o D := by
  have s := rl_productive g part
  have cov := ax.1
  have ad := fun x => rl_address g (part x)
  obtain ⟨_,sl,oe⟩ := s.slides
  have nf := fun (h : Origin L f) => ne (fun t q => ho t
    ((sl.along oe t (.inr (fun ⟨z,r,_⟩ => h z r))).mpr q))
  obtain ⟨b,U,n,fb,ab⟩ := rot f
  have pb := (cov b ab).resolve_left (fun eq => nf ((n.bridge.origin fb).mpr (eq.symm ▸ ho)))
  obtain ⟨i,ie⟩ := n.2.1 e
  have pi : Partner K f i := total_orbit_transfer (rl_motion g part n) fb ie pb (pair_self K e)
  let D := Reverse U
  have c : Coupled K D := cm_reverse n
  have ei : D e i := ie
  obtain ⟨j,ij⟩ := c.1 i
  obtain ⟨k,ok⟩ := c.1 o
  have ko := ax.pin ne ((c.bridge.origin ok).mp ho)
  have oo : D o o := ko ▸ ok
  have low (z : X) : Same L i o z ↔ Aligned L e z := by
    constructor
    · intro h
      obtain ⟨a,p⟩ := ad z
      have quiet : Same L f a o := by
        intro t rt
        refine ⟨?_,fun hit => (ho t hit).elim⟩
        intro hit
        have pa := (cov a ⟨a,p.1,fun _ => Iff.rfl⟩).resolve_left (fun eq => ho t (eq ▸ hit))
        exact (lr_cross_all ho s ⟨t,rt,fun _ => Iff.rfl⟩ pa (links_swap hit)).elim
      exact ⟨a,p.1,joint a z (axis_unit ne ho ax p) (link quiet ((cm_partner_same pi _ _).mp h))⟩
    intro al
    rcases cov z al with eq|pa
    · subst z
      exact ident
    apply (cm_partner_same pi _ _).mpr
    intro a ra
    exact ⟨fun h => (ho a h).elim,fun h => (lr_cross_all ho s ⟨a,ra,fun _ => Iff.rfl⟩ pa
      (links_swap h)).elim⟩
  have jlo : Same L i o j := by
    apply c.bridge.same ei oo ij
    intro a ra
    rcases cov a ⟨a,ra,fun _ => Iff.rfl⟩ with eq|pa
    · subst a
      exact ⟨fun h => (ho o h).elim,fun h => (ho i (links_swap h)).elim⟩
    exact ⟨fun h => (ho a h).elim,fun h => (lr_cross_all ho s pi.aligned pa h).elim⟩
  have pj := (cov j ((low j).mp jlo)).resolve_left (fun eq =>
    pi.live nf ((c.bridge.origin ij).mpr (eq.symm ▸ ho)))
  refine ⟨i,D,pi,ho,ne,cov,rot,c,ei,oo,low,?_,?_,_,⟨sl.toParallel,
    fun h => (cm_partner_same pi _ _).mpr (sl.along h)⟩,oe⟩
  · intro z
    obtain ⟨w,zw⟩ := c.1 z
    obtain ⟨_,_,m,ej⟩ := pj
    exact (bridge_pencil c.bridge ei oo zw).trans ((low w).trans
      ⟨fun a => four_aligned c.bridge.flip ij zw (total_on_axis (linked_reverse m) ej a),
       fun a => total_on_axis m ej (four_aligned c.bridge ij zw a)⟩)
  intro z
  obtain ⟨a,p⟩ := ad z
  exact ⟨a,⟨a,p.1,fun _ => Iff.rfl⟩,lr_read ho cov p⟩

#print axioms rl_orient
#print axioms rl_setup
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
