import NativeDirectionRead

/-! The common reading at the unit point is a geometric half.
For an arbitrary target, equality of the two readings at the
origin characterizes normalization. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Plus Times)
open Projective (metric plus inverse)
variable {X : Type} {Q : X → X → Prop} {e f i o x q s h t : X}
variable {A : X → X → X → Prop}

theorem midpoint_panel (p : ReciprocalPanel Q e f i) (ho : Origin Q o)
    (g : metric Q e true o x q s) : q=s ↔ Normalized Q x := by
  obtain ⟨_,l,r,u⟩ := p.toPanel
  have m := (p.metric_iff _ _ _ _ _).mp g
  have sum := l.commute ho (p.normalized m).2.2
  obtain ⟨_,⟨a,pair,add⟩,inv⟩ := Basis.origin_spread p ho m
  change Plus Q e f e a _ at add
  have rs := ((l.vertical ho).mpr sum).axes.1
  obtain ⟨_,prod⟩ := l.product_exists r u (PencilMoves.gram_axis pair) rs
  have step := l.right_dist r u p.no_box add (l.one_times rs) prod inv
  have aq : Times Q e f a s q := l.cancel ho step sum ▸ prod
  apply Iff.trans _ (unit_iff p).symm
  constructor
  · intro eq
    have ns := (l.factors_nonzero r u inv (l.unit_from_reflection r)).2
    exact l.right_cancel r u p.no_box ns (eq ▸ aq) (l.one_times rs) ▸ pair
  · intro unit
    exact (l.full_rays r u).single (l.pairing_unique r u pair unit ▸ aq) (l.one_times rs)

theorem midpoint_iff (m : Mobile Q e f i) (ho : Origin Q o)
    (g : metric Q e true o x q s) : q=s ↔ Normalized Q x :=
  midpoint_panel m.panel ho g

theorem half (m : Mobile Q e f i) (ho : Origin Q o) :
    ∃ h t, metric Q e true o e h h ∧ plus Q e h h e ∧ plus Q e e e t ∧
      inverse Q e t h ∧ inverse Q e h t := by
  have p := m.panel
  obtain ⟨q,h,g,_⟩ := m.bootstrap.full o e
  obtain rfl := (midpoint_iff m ho g).mpr (normalized_unit p)
  have reading := (p.metric_iff _ _ _ _ _).mp g
  obtain ⟨t,⟨a,pair,sum⟩,inv⟩ := Basis.origin_spread p ho reading
  obtain rfl := p.moves.pairing_unique p.reflection p.projection pair (p.moves.unit_pairing p.reflection)
  exact ⟨_,t,g,(p.plus_iff _ _ _).mpr (p.normalized reading).2.2,
    (p.plus_iff _ _ _).mpr sum,(p.inverse_iff _ _).mpr inv,
    (p.inverse_iff _ _).mpr (p.drawing_comm inv)⟩

theorem half_unique (p : ReciprocalPanel Q e f i) (double : plus Q e e e t)
    (inv : inverse Q e t h) (x : X) : plus Q e x x e ↔ x=h := by
  obtain ⟨_,l,r,u⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have two := (p.plus_iff _ _ _).mp double
  have th := (p.inverse_iff _ _).mp inv
  obtain ⟨nt,_⟩ := l.factors_nonzero r u th (l.unit_from_reflection r)
  have rh := show NativeIncidencePlane.Radial Q e h from by
    obtain ⟨_,_,_,g,_⟩ := th
    exact g.2.1
  apply (p.plus_iff _ _ _).trans
  constructor
  · intro sum
    have rx := ((l.vertical ho).mpr sum).axes.1
    obtain ⟨_,tx⟩ := l.product_exists r u two.1 rx
    have eq := l.single ho (l.right_dist r u p.no_box two (l.one_times rx) (l.one_times rx) tx) sum
    exact PencilMoves.cancel_factor (l.full_rays r u) nt (eq ▸ tx) th
  · rintro rfl
    exact l.right_dist r u p.no_box two (l.one_times rh) (l.one_times rh) th

theorem Observed.midpoint_iff (v : Observed A) (ho : Origin (Flow.Contact A) o)
    (g : Flow.Rebuild A o x q s) : q=s ↔ Normalized (Flow.Contact A) x := by
  obtain ⟨_,_,d,_,r,_⟩ := v.solution
  exact Direction.midpoint_iff (d.mobile ho) ho ((r.decodes.read _ _ _ _).mp g)

theorem Observed.half (v : Observed A) :
    ∃ o e h t, Origin (Flow.Contact A) o ∧ Flow.UnitMark A e ∧
      A o e h ∧ Flow.Rebuild A o e h h ∧
      Flow.Evaluate A plus h h e ∧ Flow.Evaluate A plus e e t ∧
      Flow.Invert A t h ∧ Flow.Invert A h t ∧
      ∀ x, Flow.Evaluate A plus x x e ↔ x=h := by
  obtain ⟨e,_,d,ch,r,_⟩ := v.solution
  obtain ⟨o,ho⟩ := d.tests.origin
  have m := d.mobile ho
  obtain ⟨h,t,g,add,double,inv,rev⟩ := Direction.half m ho
  have label : A o e h := ch.elim (fun a => (a _ _ _).mpr ⟨h,g⟩) (fun a => (a _ _ _).mpr ⟨h,g⟩)
  have ar := r.arithmetic
  exact ⟨o,e,h,t,ho,(r.decodes.unit _).mpr rfl,label,(r.decodes.read _ _ _ _).mpr g,
    (ar.plus _ _ _).mpr add,(ar.plus _ _ _).mpr double,
    (ar.inverse _ _).mpr inv,(ar.inverse _ _).mpr rev,
    fun x => (ar.plus _ _ _).trans (half_unique m.panel double inv x)⟩

#print axioms midpoint_panel
#print axioms midpoint_iff
#print axioms half
#print axioms half_unique
#print axioms Observed.midpoint_iff
#print axioms Observed.half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
