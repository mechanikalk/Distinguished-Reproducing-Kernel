import BinaryReturnRows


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

theorem br_orient (g : br_base K e f o)
    (sweep : RawOrient K e) : Orient K e := by
  intro x
  obtain ⟨y,U,j,xy,a⟩ := sweep x
  exact ⟨y,⟨U,g.2.1 _ j,xy⟩,a⟩

/-- A move taking the transverse mark into the first pencil
    also supplies a move back. Its second image is forced by
    silence on the perpendicular pencil. -/
theorem br_exchange (g : br_base K e f o)
    (ne : ¬ Origin L e) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (rot : RawOrient K e) :
    ∃ i D, Partner K f i ∧ se_setup K e i o D := by
  have cov := ax.1
  have ad := g.1
  obtain ⟨_,sl,oe⟩ := g.2.2
  have nf := fun (h : Origin L f) => ne (fun t q => ho t
    ((sl.along oe t (.inr (fun ⟨z,r,_⟩ => h z r))).mpr q))
  obtain ⟨b,U,n,fb,ab⟩ := rot f
  have pb := (cov b ab).resolve_left (fun eq => nf ((n.bridge.origin fb).mpr (eq.symm ▸ ho)))
  obtain ⟨i,ie⟩ := n.2.1 e
  have pi : Partner K f i := total_orbit_transfer (g.2.1 _ n) fb ie pb (pair_self K e)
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
        exact (bn_cross ho g ⟨t,rt,fun _ => Iff.rfl⟩ pa (links_swap hit)).elim
      exact ⟨a,p.1,joint a z (axis_unit ne ho ax p) (link quiet ((cm_partner_same pi _ _).mp h))⟩
    intro al
    rcases cov z al with eq|pa
    · subst z
      exact ident
    apply (cm_partner_same pi _ _).mpr
    intro a ra
    exact ⟨fun h => (ho a h).elim,fun h => (bn_cross ho g ⟨a,ra,fun _ => Iff.rfl⟩ pa
      (links_swap h)).elim⟩
  have jlo : Same L i o j := by
    apply c.bridge.same ei oo ij
    intro a ra
    rcases cov a ⟨a,ra,fun _ => Iff.rfl⟩ with eq|pa
    · subst a
      exact ⟨fun h => (ho o h).elim,fun h => (ho i (links_swap h)).elim⟩
    exact ⟨fun h => (ho a h).elim,fun h => (bn_cross ho g pi.aligned pa h).elim⟩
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


theorem br_frame_at (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) (thin : Thin L) (ax : AxisOrbit K e o) (ex : L e x)
    (test : rl_patch L e f) :
    ∃ i, Partner K f i ∧ Trial K e i o ∧ WeakSite L e i o ∧ Spine L e i o := by
  have base := br_basis g part
  have ne : ¬ Origin L e := fun z => z _ ex
  have joint := br_global g part ho ne ax test
  obtain ⟨_,pt,et⟩ := bn_probe base ho ax.1 ex
  have rot := bn_orient base joint ho ax.1 (br_pivot g part ho ax test) ex
  obtain ⟨i,D,pi,h⟩ := br_exchange base ne ho ax joint rot
  have det : rl_detect L e i := fun x y a b => joint x y a ((cm_partner_same pi x y).mp b)
  obtain ⟨ei,ie,_⟩ := se_swap h
  have c := se_coupled h det et pt
  have w : Trial K e i o :=
    ⟨br_unit g part ho,ho,ax,br_orient base rot,_,base.2.1 _ c,ei,ie,fun _ _ _ _ _ => c.stable⟩
  obtain ⟨M,m,oe⟩ := base.2.2
  have sl : Slide L i M := ⟨m.toParallel,fun hx => (cm_partner_same pi _ _).mpr (m.along hx)⟩
  have site := w.site ne thin det sl oe base.1
  exact ⟨i,pi,w,site,site.spine sl oe ne⟩

theorem br_frame (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (move : br_change L) (one : rl_once L e o) (test : rl_patch L e f) :
    ∃ i, Partner K f i ∧ Trial K e i o ∧ WeakSite L e i o ∧ Spine L e i o := by
  obtain ⟨ho,thin,ax,_,ex⟩ := br_setup g part move one
  exact br_frame_at g part ho thin ax ex test

#print axioms br_orient
#print axioms br_exchange
#print axioms br_frame_at
#print axioms br_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
