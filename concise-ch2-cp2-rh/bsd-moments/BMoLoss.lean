import BMoLossStep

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
variable {F G H W R : X → X → Prop}

/-- Follow the same decomposition through every pass. Each full scan
    includes the input at its own index. Hence the original nonblank
    witness d in the nonnegative row survives every pass. -/
theorem bmo_loss_chain (w : rw_marked Q e o f M D P)
    (keep : BOData Q e o F) (rest : BOData Q e o G)
    (add : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → IntrinsicSum Q x y z)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (di : F d i) (ni : ¬ SameRow Q i o)
    (steps : BORepeat Q e o G j R) :
    ∃ S T, BORepeat Q e o F j S ∧ BORepeat Q e o H j T ∧
      (∀ n x, rc_count Q e o n → ¬ SameRow Q n o → S n x → rc_count Q e o x) ∧
      (∃ v, S d v ∧ ¬ SameRow Q v o) ∧
      ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
        S n x → R n y → T n z → IntrinsicSum Q x y z := by
  refine (steps (fun k U => BOData Q e o U ∧
    ∃ S T, BORepeat Q e o F k S ∧ BORepeat Q e o H k T ∧
      (∀ n x, rc_count Q e o n → ¬ SameRow Q n o → S n x → rc_count Q e o x) ∧
      (∃ v, S d v ∧ ¬ SameRow Q v o) ∧
      ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
        S n x → U n y → T n z → IntrinsicSum Q x y z) ?_ ?_).2
  · exact fun _ ko => ⟨rest,F,H,bo_begin ko,bo_begin ko,pos,⟨i,di,ni⟩,add⟩
  rintro a b U ⟨aux,S,T,left,full,counts,⟨x,dx,nx⟩,rel⟩ ab
  have src := (bo_layer w keep left).2
  obtain ⟨v,dv⟩ := (bo_repeat_data w src).1 d hd nd
  have nv := fun vo => nx (bsz_scan_zero w src counts dv vo hd nd (cd_self w hd) (bo_inside w) dx)
  exact ⟨bo_repeat_data w aux,_,_,bo_more left ab,bo_more full ab,
    fun _ _ _ _ => bsz_div_scan w counts,⟨v,dv,nv⟩,
    fun _ _ _ _ _ _ => bmo_loss_div w src aux rel⟩

/-- A single nonzero entry d of a nonnegative difference suffices.
    The same 8d works at every successful positive depth of G. -/
theorem bmo_separate (w : rw_marked Q e o f M D P)
    (keep : BOData Q e o F) (rest : BOData Q e o R) (data : BOData Q e o G)
    (add : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → R n y → G n z → IntrinsicSum Q x y z)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (di : F d i) (ni : ¬ SameRow Q i o) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      ∀ j, ¬ SameRow Q j o → BOFades Q e o G j →
        ∀ H, BORepeat Q e o R j H → BMoLossAt Q e o k H := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,dd⟩ := plus d d
  have hl := count_add w hd hd dd
  obtain ⟨m,ll⟩ := plus l l
  have hm := count_add w hl hl ll
  have nm := bmo_loss_live w hl (bmo_loss_live w hd nd dd) ll
  obtain ⟨k,mm⟩ := plus m m
  have hk := count_add w hm hm mm
  have nk := bmo_loss_live w hm nm mm
  refine ⟨k,hk,nk,?_⟩
  intro j nj fade H passes
  refine bo_last passes (fun a U => ¬ SameRow Q a o → BOFades Q e o G a →
    BMoLossAt Q e o k U) (fun _ ao na _ => (na ao).elim) ?_ nj fade
  intro a b R prev ab _ small
  obtain ⟨S,T,left,full,counts,⟨x,dx,nx⟩,rel⟩ :=
    bmo_loss_chain w keep rest add pos hd nd di ni prev
  have thin := (bo_replace w data data (fun n x y hn nn =>
    data.2.2 n n x y hn nn am_refl) (bo_more full ab) am_refl).mp small
  exact bmo_loss_step w (bo_layer w keep left).2 (bo_layer w rest prev).2
    (bo_layer w data full).2 rel counts hd nd dx nx dd ll mm hk nk thin

/-- The multiplier 8·2^s is chosen before the number of subsequent
    passes. The cutoff may depend on that number. Only the final
    original total is required to pass the growth test. -/
theorem bmo_loss_uniform (w : rw_marked Q e o f M D P)
    (path : BInStack Q e o (BAOnes Q e) s W) (data : BOData Q e o G) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      ∀ j, ¬ SameRow Q j o → BOFades Q e o G j →
        ∀ H, BORepeat Q e o (BSzRest Q e o W G) j H → BMoLossAt Q e o k H := by
  have src := (bin_layer w (ba_ones w) path).2
  have keep := bsz_keep w src src
  have rest := bsz_rest w src data
  have pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o →
      BSzKeep Q e o W W n x → rc_count Q e o x := by
    rintro n x hn nn (⟨_,nx⟩|⟨_,xo⟩)
    · exact bsz_pos w path n x hn nn nx
    exact rc_null xo
  obtain ⟨d,i,hd,nd,di,ni⟩ := bmo_loss_first w path
  exact bmo_separate w keep rest data (fun _ _ _ _ => bsz_add w src data) pos hd nd di ni

/-- At any positive successful depth of G the same depth fails for
    the remainder after subtraction at input, with a signed bound
    on every presentation of that layer. -/
theorem bmo_loss (w : rw_marked Q e o f M D P)
    (path : BInStack Q e o (BAOnes Q e) s W) (data : BOData Q e o G)
    (nj : ¬ SameRow Q j o) (fade : BOFades Q e o G j) :
    (∀ H, BORepeat Q e o (BSzRest Q e o W G) j H → BMoLoss Q e o H) ∧
      ¬ BOFades Q e o (BSzRest Q e o W G) j := by
  obtain ⟨k,hk,nk,loss⟩ := bmo_loss_uniform w path data
  have all := loss j nj fade
  refine ⟨fun H steps => ⟨k,hk,nk,all H steps⟩,?_⟩
  rintro ⟨H,steps,thin⟩
  have rest := bsz_rest w (bin_layer w (ba_ones w) path).2 data
  exact bmo_loss_not w (bo_layer w rest steps).2 ⟨k,hk,nk,all H steps⟩ thin

#print axioms bmo_loss_chain
#print axioms bmo_separate
#print axioms bmo_loss_uniform
#print axioms bmo_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
