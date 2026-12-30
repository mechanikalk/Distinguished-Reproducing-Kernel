import BGrAlternateSign

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G : X → X → Prop}
variable {e o f i p r s : X}

/-- One divisor pass reduces the guaranteed ratio by one and preserves
    the alternating signs and the power bounds. -/
theorem bgr_alternate_pass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (hp : CountPrime Q e o p)
    (hs : rc_count Q e o s) (sr : IntrinsicSum Q s e r)
    (alt : BGrAlt Q e o p r F) : BGrAlt Q e o p s (BODiv Q e o F) := by
  have out := bo_repeat_data w data
  have unit : BODiv Q e o F e e := bo_initial w (cd_self w (count_one w)) one
  intro k d b t z pow pd dt bz
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨x,dx⟩ := data.1 d hd nd
  obtain ⟨y,by'⟩ := data.1 b (count_mul w hp.1 hd pd) (aq_live w pd hp.2.1 nd)
  have clip : BGrClip Q e o x t := by
    refine rpow_induct pow (fun _ a => ∀ u v, F a u → BODiv Q e o F a v →
      BGrClip Q e o u v) ?_ ?_ x t dx dt
    · intro _ a _ ae u v au av
      have he := count_one w
      have ne := am_one_live w
      have eu := data.2.2 e a e u he ne (am_rev ae) one au
      have ev := out.2.2 e a e v he ne (am_rev ae) unit av
      exact bgr_alternate_clip w he he (bo_inside w) (.inl ⟨am_rev eu,am_rev ev⟩)
    intro _ _ a c old ih _ pa u v cu cv
    obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp old p).1 am_refl)
    obtain ⟨l,al⟩ := data.1 a ha na
    obtain ⟨m,am⟩ := out.1 a ha na
    exact (bgr_alternate_pair w data hp hs sr alt old pa al cu am cv (ih l m al am)).1
  exact (bgr_alternate_pair w data hp hs sr alt pow pd dx by' dt bz clip).2

/-- The original ratio covers all the passes at this prime. Reading
    the first member of each final pair includes the unit power. -/
theorem bgr_alternate (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (hp : CountPrime Q e o p)
    (path : BORepeat Q e o F i G) (hs : rc_count Q e o s)
    (si : IntrinsicSum Q s i r) (alt : BGrAlt Q e o p r F) :
    BGrPower Q e o p G := by
  have last : BGrAlt Q e o p s G := by
    refine (path (fun j H => BOData Q e o H ∧ H e e ∧
      ∀ a, rc_count Q e o a → IntrinsicSum Q a j r → BGrAlt Q e o p a H)
      ?_ ?_).2.2 s hs si
    · intro j jo
      refine ⟨data,one,?_⟩
      intro a _ aj k d b x y pow pd dx by'
      obtain ⟨u,v,z,hu,hv,ud,vb,ru,zv,sign⟩ := alt k d b x y pow pd dx by'
      exact ⟨u,v,z,hu,hv,ud,vb,am_move w ru (am_rev ((rc_add_zero w jo).mp aj))
        am_refl am_refl,zv,sign⟩
    rintro j l H ⟨src,unit,ih⟩ jl
    refine ⟨bo_repeat_data w src,bo_initial w (cd_self w (count_one w)) unit,?_⟩
    intro a ha al
    obtain ⟨b,ab⟩ := (an_group w).reversible.toProbeSum.total a e
    exact bgr_alternate_pass w src unit hp ha ab
      (ih b (rc_succ ha ab) (defect_assoc w ab (an_swap w jl) al))
  intro k d x pow dx
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨b,hb,pd⟩ := cd_mul w hp.1 hd
  obtain ⟨y,by'⟩ := (bo_layer w data path).2.1 b hb (aq_live w pd hp.2.1 nd)
  obtain ⟨u,_,_,hu,_,ud,_,_,_,sign⟩ := last k d b x y pow pd dx by'
  refine ⟨u,hu,ud,?_⟩
  rcases sign with ⟨xu,_⟩|⟨ux,_⟩
  · exact .inl xu
  exact .inr ux

#print axioms bgr_alternate_pass
#print axioms bgr_alternate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
