import ReturnGrowTurnExchange

/-! A single transverse alignment with coupled readings supplies the frame. The other alignments act only on incident entries and the origin row. -/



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

theorem gr_exchange (g : br_base K e f o)
    (ne : ¬ Origin L e) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (rot : Orient K e)
    (one : ∃ b U, Coupled K U ∧ U f b ∧ Aligned L e b) :
    ∃ i D, Partner K f i ∧ gr_setup K e i o D := by
  have cov := ax.1
  have ad := g.1
  obtain ⟨_,sl,oe⟩ := g.2.2
  have nf := fun (h : Origin L f) => ne (fun t q => ho t
    ((sl.along oe t (.inr (fun ⟨z,r,_⟩ => h z r))).mpr q))
  obtain ⟨b,U,n,fb,ab⟩ := one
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

theorem gr_detect (ho : Origin L o) (ne : ¬ Origin L e) (ax : AxisOrbit K e o)
    (pt : Partner K e t) (et : L e t)
    (rot : Orient K e) (reach : sx_reach L e f) : Detects L e f := by
  intro x off
  rcases reach x with ⟨z,rz,xz⟩|al
  · exact (off z (.inl rz) xz).elim
  have same : Same L f o x :=
    fun z rz => ⟨fun h => (ho z h).elim,fun h => (off z (.inr rz) h).elim⟩
  obtain ⟨b,⟨D,m,fb⟩,ab⟩ := rot f
  have d := Transport.links m
  obtain ⟨c,oc⟩ := d.left o
  have co := ax.pin ne ((d.origin oc).mp ho)
  subst c
  obtain ⟨y,xy⟩ := d.left x
  apply (d.origin xy).mpr
  have ay := four_aligned d fb xy al
  rcases ax.1 b ab with eq|pb
  · subst b
    have hf := (d.origin fb).mpr ho
    exact (d.origin xy).mp (fun z h => off z (.inr (.inr fun ⟨_,k,_⟩ => hf _ k)) h)
  obtain ⟨_,_,p,eb⟩ := id pb
  rcases ax.1 y (total_on_axis p eb ay) with eq|py
  · exact eq.symm ▸ ho
  obtain ⟨u,pu,yu⟩ := sx_hits pt et py
  have h := (cm_partner_same pb _ _).mp (d.same fb oc xy same)
  exact (ho u ((h _ (ax.2 _ _ (pair_self K e) pu)).mpr yu)).elim

theorem gr_distinguish (g : br_base K e f o) (ho : Origin L o) (live : ¬ Origin L e)
    (ax : AxisOrbit K e o) (rot : Orient K e) (det : Detects L e f) :
    rl_detect L e f := by
  obtain ⟨_,m,me⟩ := g.2.2
  have nf := fun (h : Origin L f) => live (fun t q => ho t
    ((m.along me t (.inr (fun ⟨z,r,_⟩ => h z r))).mpr q))
  intro x y u v
  obtain ⟨_,p,px⟩ := rl_translate ho live ax rot m.toParallel me x
  exact detects_row det (fun _ _ => links_swap) ho live nf p px u v

theorem gr_frame (g : br_base K e f o) (row : ConstantRow K o e)
    (ho : Origin L o) (thin : Thin L) (ax : AxisOrbit K e o) (ex : L e x)
    (rot : Orient K e) (det : Detects L e f)
    (one : ∃ b U, Coupled K U ∧ U f b ∧ Aligned L e b) :
    ∃ i, Partner K f i ∧ Trial K e i o ∧ Spine L e i o := by
  have ne : ¬ Origin L e := fun z => z _ ex
  have joint := gr_distinguish g ho ne ax rot det
  obtain ⟨_,pt,et⟩ := bn_probe g ho ax.1 ex
  obtain ⟨i,D,pi,h⟩ := gr_exchange g ne ho ax joint rot one
  have sep : rl_detect L e i := fun x y a b => joint x y a ((cm_partner_same pi x y).mp b)
  obtain ⟨ei,ie,_⟩ := gr_swap h
  have c := gr_coupled h sep et pt
  have w : Trial K e i o :=
    ⟨row,ho,ax,rot,_,g.2.1 _ c,ei,ie,fun _ _ _ _ _ => c.stable⟩
  obtain ⟨M,m,oe⟩ := g.2.2
  have sl := (br_slide pi).mp m
  have site := w.site ne thin sep sl oe g.1
  exact ⟨i,pi,w,site.spine sl oe ne⟩

theorem gr_spine (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (thin : Thin Q)
    (s : Equivalent Q (Links (sx_edges Q e o)))
    (ax : AxisOrbit (sx_edges Q e o) e o) (rot : Orient (sx_edges Q e o) e)
    (sl : Slide Q f M) (oe : M o e) (ao : M a o) (ae : Q a e) (reach : sx_reach Q e f)
    (one : ∃ b U, sc_turn Q U ∧ U f b ∧ Aligned Q e b) :
    ∃ i, Spine Q e i o ∧ Anchor Q e := by
  let A := sx_edges Q e o
  have ho := (s.origin o).mp zero
  have ne : ¬ Origin (Links A) e := fun z => z _ ((s _ _).mp (sym _ _ ae))
  have h := bn_move_slide s sl
  have cover := sx_reach_move s reach
  obtain ⟨t,pt,et⟩ := sx_contact ho ne ax h oe ao ((s _ _).mp ae) cover
  have g : br_base A e f o := by
    refine ⟨?_,fun _ => sx_keep s,_,h,oe⟩
    intro x
    obtain ⟨u,r,k⟩ := sx_project ho ax h oe pt et cover x
    exact sx_address r k
  have small : Thin (Links A) := fun {x y} row => thin
    (fun z => (s _ _).trans ((row z).trans (s _ _).symm))
  obtain ⟨b,U,r,fb,ab⟩ := one
  obtain ⟨i,fi,_,p⟩ := gr_frame g (sx_vertex zero) ho small ax et rot
    (gr_detect ho ne ax pt et rot cover) ⟨b,U,sc_coupled s r,fb,(aligned_change s _ _).mp ab⟩
  have q := spine_under s.reverse p
  have pre := q.predecessor (bn_move_slide s.reverse ((br_slide fi).mp h)) oe ao
  exact ⟨i,q,o,a,zero,pre.1,pre.2,ae⟩

theorem gr_rows (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (ax : AxisOrbit (sx_edges Q e o) e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (nf : ¬ Origin Q f) (sl : Slide Q f M) (ao : M a o) (oe : M o e) (ae : Q a e)
    (reach : sx_reach Q e f) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop),
      Bridge Q R G ∧ ∀ u v, SameRow R u v → u=v := by
  have s := sx_graph sym zero ne
  have rot := gr_orient s turn
  let A := sx_edges Q e o
  have ho := (s.origin o).mp zero
  have live : ¬ Origin (Links A) e := fun z => ne ((s.origin _).mpr z)
  have h := bn_move_slide s sl
  have cover := sx_reach_move s reach
  obtain ⟨t,pt,et⟩ := sx_contact ho live ax h oe ao ((s _ _).mp ae) cover
  have proj := sx_project ho ax h oe pt et cover
  have base : br_base A e f o := by
    refine ⟨?_,fun _ => sx_keep s,_,h,oe⟩
    intro x
    obtain ⟨u,ru,hx⟩ := proj x
    exact sx_address ru hx
  have sep := gr_distinguish base ho live ax rot (gr_detect ho live ax pt et rot cover)
  obtain ⟨b,⟨D,d,fb⟩,ab⟩ := rot f
  have br := Transport.links d
  have nb := fun z => nf ((s.origin _).mpr ((br.origin fb).mpr z))
  have pb := sc_at ho ax nb ab
  obtain ⟨total,eq⟩ := ir_coordinates ho ax pt et fb br pb sep proj
  have cov : ∀ x, ∃ p, ir_coord Q D e x p :=
    fun x => (total x).imp (fun p => (ir_move_coord s x p).mpr)
  have read : ∀ x y p q, ir_coord Q D e x p → ir_coord Q D e y q → (SameRow Q x y ↔ p=q) := by
    intro x y p q xp yq
    have move : SameRow Q x y ↔ SameRow (Links A) x y :=
      ⟨fun t z => (s _ _).symm.trans ((t z).trans (s _ _)),
       fun t z => (s _ _).trans ((t z).trans (s _ _).symm)⟩
    exact move.trans (eq _ _ _ _ ((ir_move_coord s x p).mp xp) ((ir_move_coord s y q).mp yq))
  exact ⟨_,_,_,ir_bridge sym cov read,ir_unique sym cov read⟩

#print axioms gr_exchange
#print axioms gr_detect
#print axioms gr_distinguish
#print axioms gr_frame
#print axioms gr_spine
#print axioms gr_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
