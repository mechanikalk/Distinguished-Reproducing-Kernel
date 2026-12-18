import RHTransitSlide


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The invariant predicates include the saturated graph of each
    recovered slide. The reference f is internal to this proof. -/
theorem transit_follow (sym : ∀ x y, Q x y → Q y x)
    (sep : ∀ k, Q k e → Generation.Separates Q f k)
    (axis : ∀ a, Contact.Agree Q f a e ↔ Contact.A Q e a)
    (same : ∀ l i, Q l i → (∀ t, Contact.A Q e t → ¬ Q l t) →
      ∀ j, Contact.A Q f j ↔ Contact.A Q l j)
    (m : Slide Q f M) (xy : M x y) (link : ProjectionLink Q e x y u v) :
    ∃ w, M u w ∧ SameRow Q w v := by
  apply (link (fun p q => ∃ w, M p w ∧ SameRow Q w q) ?_).mp ⟨y,xy,am_refl⟩
  intro l i li miss k r s a b ke rs
  exact transit_keep sym sep axis m ke (fun j fj => rs j ((same l i li miss j).mp fj))

/-- The unit comparison and the full addition graph on arbitrary
    inputs are recovered together. The blank can have several names. -/
theorem transit_value (sol : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) ∧
    ∀ o a x y, Origin Q o → Contact.A Q e a →
      (ProjectionLink Q e o a x y ↔ IntrinsicSum Q a x y) := by
  obtain ⟨cells,fixed,quiet,_⟩ := finish_necessary sol
  obtain ⟨sym,ee,_,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  have whole := (self_return_iff.mp cells).2.2
  have norm := (normalize_criterion.mp sol).2.2.1
  obtain ⟨_,_,_,s⟩ := sol
  have dirs := contact_directions s ee
  obtain ⟨_,_,run,_,R,_,f,_,tr,fe,ej,jj,off,both,⟨_,d,m,fd,de⟩,_⟩ := contact_directions s ee
  obtain ⟨rot,o,T,zero,slide,oe,cover⟩ := early_prepare sym ee whole tr fe ej jj off both m fd de
  have ff := (rot.1.edge fe fe).mpr ee
  have df := (m.2.2 fd f (.inl rfl)).mp ff
  have probe (k x : X) : (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t := by
    rcases resolve k x with h|⟨_,z,h⟩
    · exact .inl h
    exact .inr (fun i ki xi => z i ((h i ki).mp xi))
  have unlit (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    off f e fe b (local_incidence fb) (sym _ _ eb)
  have perp := silence_perp (echo_contact.mp ⟨sym,norm⟩) zero ee ff unlit probe both
  have line (l i : X) (li : Q l i) (miss : ∀ t, Contact.A Q e t → ¬ Q l t) :=
    echo_line sym norm ff ((perp l).2.mpr miss) li
  have sep (k : X) (ke : Q k e) : Generation.Separates Q f k :=
    early_separate_f sym ee zero rot fe run cover slide oe ke
  have axis := local_polar sym ee whole rot fe both
  constructor
  · intro a b ea eb
    have ae := (axis a).mpr ea
    constructor
    · intro hit
      have eq := ge_touch (frame_direction.mp eb) ee (sym _ _ hit)
      exact transit_edge ff (fun i ei => hs_perp_line rot fe (frame_direction.mp ei))
        ee ae ea eb (fun _ _ => Iff.rfl) (fun i _ => eq i)
    intro link
    obtain ⟨M,n,move⟩ := table_move sym ee whole zero slide oe both ae
    obtain ⟨v,av,vb⟩ := transit_follow sym sep axis line n move link
    have row := am_trans (pmx_row sym (pmx_of n.toParallel) move av am_refl) vb
    exact sym _ _ ((row e).mp ee)
  intro z a x y blank ea
  constructor
  · intro link
    obtain ⟨_,M,n,za,_⟩ := axis_sum_total sym ee zero run slide oe (frame_direction.mp ea) o
    have row : SameRow Q o z := fun i => ⟨fun h => (zero i h).elim,fun h => (blank i h).elim⟩
    obtain ⟨b,zb⟩ := n.toParallel.total z
    have ba := pmx_row sym (pmx_of n.toParallel) zb za (am_rev row)
    have sat := axis_slide_sat n
    have start : ∃ i, M z i ∧ SameRow Q i a := ⟨b,zb,ba⟩
    obtain ⟨w,zw,wy⟩ := transit_follow sym sep axis line sat start link
    exact ((axis_sum_iff dirs blank rot fe).mp
      (show AxisSum Q f z a x y from
        ⟨_,axis_slide_sat sat,⟨a,start,am_refl⟩,w,zw,wy⟩)).2
  intro add
  obtain ⟨_,n,za,xy⟩ := (axis_sum_iff dirs blank rot fe).mpr ⟨frame_direction.mp ea,add⟩
  exact transit_three sym ee whole blank rot fe de df axis n za xy

#print axioms transit_follow
#print axioms transit_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
