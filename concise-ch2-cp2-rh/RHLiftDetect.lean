import RHLiftProxy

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


/-- A representative on the unit axis gives either an actual hit
    or a proof that no paired change can give a hit. -/
theorem lift_decide_unit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (proxy : ∀ k, Q k e → ∀ y, ∃ a, Aligned Q e a ∧ Same Q k y a)
    (ke : Q k e) (y : X) : (∃ H G i, sc_pair Q H G ∧ H k i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H k i → ¬ Q i y) := by
  obtain ⟨a,ea,ya⟩ := proxy k ke y
  rcases contact_reach sym loop run ea with z|⟨_,_,p,h⟩
  · right
    intro H G i q ki iy
    exact z i (((frame_directional sym).mpr ya i
      (frame_direction.mpr (q.1.aligned ki))).mp (sym _ _ iy))
  obtain ⟨i,ki⟩ := p.2.1.1 k
  have ai := (p.2.2 h ki).mp (sym _ _ ke)
  have yi := ((frame_directional sym).mpr ya i
    (frame_direction.mpr (p.2.1.aligned ki))).mpr ai
  exact .inl ⟨_,_,i,sc_swap sym p,ki,sym _ _ yi⟩

/-- Moving along the direction does not change detectability. -/
theorem lift_decide_along (p : sc_pair Q A B) (uk : A u k)
    (h : (∃ H G i, sc_pair Q H G ∧ H u i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H u i → ¬ Q i y)) :
    (∃ H G i, sc_pair Q H G ∧ H k i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H k i → ¬ Q i y) := by
  rcases h with ⟨_,_,i,q,ui,iy⟩|miss
  · exact .inl ⟨_,_,i,sc_join (rb_shift_back p) q,⟨u,uk,ui⟩,iy⟩
  exact .inr fun _ _ i q ki => miss _ _ i (sc_join p q) ⟨k,uk,ki⟩

/-- Both alternatives transport through the perpendicular motion.
    No identification of the labels on the two axes is used. -/
theorem lift_decide_across (rot : hs_perp_motion Q R) (ku : R k u) (yv : R y v)
    (h : (∃ H G i, sc_pair Q H G ∧ H u i ∧ Q i v) ∨
      (∀ H G i, sc_pair Q H G → H u i → ¬ Q i v)) :
    (∃ H G i, sc_pair Q H G ∧ H k i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H k i → ¬ Q i y) := by
  rcases h with ⟨_,_,i,q,ui,iv⟩|miss
  · obtain ⟨t,ti⟩ := rot.1.right i
    exact .inl ⟨_,_,t,ir_pair rot.1.flip q,⟨u,i,ku,ti,ui⟩,(rot.1.edge ti yv).mpr iv⟩
  right
  intro H G i q ki iy
  obtain ⟨t,it⟩ := rot.1.left i
  exact miss _ _ t (ir_pair rot.1 q) ⟨k,i,ku,it,ki⟩ ((rot.1.edge it yv).mp iy)

/-- The two available directions suffice to decide detectability
    everywhere. A point off the first axis has a transverse contact. -/
theorem lift_decide_cell (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (k y : X) :
    (∃ H G i, sc_pair Q H G ∧ H k i ∧ Q i y) ∨
      (∀ H G i, sc_pair Q H G → H k i → ¬ Q i y) := by
  have decideAt {b : X} (h : Q b e) := lift_decide_unit sym loop run (lift_proxy sym loop run rot fe eq) h
  rcases lift_cover sym loop run rot fe eq k with ⟨t,ft,kt⟩|ek
  · obtain ⟨_,_,p,h⟩ := (lift_other sym loop run rot fe
      (frame_direction.mpr (rw_align ft))).resolve_left (fun z => z k (sym _ _ kt))
    obtain ⟨a,ak⟩ := p.2.1.2.1 k
    have af := (sc_swap sym p).2.2 ak h |>.mpr kt
    obtain ⟨u,au⟩ := rot.1.left a
    obtain ⟨v,yv⟩ := rot.1.left y
    exact lift_decide_along (sc_swap sym p) ak (lift_decide_across rot au yv
      (decideAt ((rot.1.edge au fe).mp af) v))
  rcases contact_reach sym loop run ek with z|⟨_,_,p,h⟩
  · exact .inr fun _ _ _ q ki => (sc_origin q ki).mp z y
  exact lift_decide_along p h (decideAt loop y)

/-- Full opposite return with no projection assumption and no
    identification of a point by its own reading. -/
theorem lift_whole (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) : WholeReading Q e := by
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    rot.2 f e fe e (frame_direction.mp (all f)) loop
  obtain ⟨o,zero,_⟩ := lift_blank sym loop run rot fe eq
  refine (raw_whole sym loop).mpr ⟨run,?_⟩
  intro k y
  rcases lift_decide_cell sym loop run rot fe eq k y with ⟨_,_,_,p,h,hit⟩|miss
  · exact lift_detect sym loop off run p h hit
  exact ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),fun _ _ p i j ki _ =>
    ⟨fun iy => (miss _ _ i (repeat_paired.mp p) ki iy).elim,
     fun jo => (zero j (sym _ _ jo)).elim⟩,.inl zero⟩

#print axioms lift_decide_unit
#print axioms lift_decide_along
#print axioms lift_decide_across
#print axioms lift_decide_cell
#print axioms lift_whole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
