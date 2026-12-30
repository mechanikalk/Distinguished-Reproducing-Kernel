import RHSelfReturn
import RHSelfDirection
import RHLocalCriterion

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


/-- The reference-direction split in (4) decides every contact.
    The case of distinct rows uses e itself as the common test. -/
theorem self_decide (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (x y : X) : Q x y ∨ ¬ Q x y := by
  obtain ⟨a,r⟩ := ((raw_whole sym loop).mp whole).2 x y
  have eq := r.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) x e rfl rfl
  rcases r.1 with row|apart
  · exact .inl (eq.mpr (sym _ _ ((row e).mpr loop)))
  exact .inr fun h => apart ⟨e,loop,sym _ _ (eq.mp h)⟩

/-- If all paired changes fix the reference, silence at that
    mark extends to its entire direction. -/
theorem self_stationary (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e)
    (fixed : ∀ H G a, sc_pair Q H G → H e a → SameRow Q e a)
    (miss : ¬ Q x e) : sx_quiet Q e x := by
  have run := ((raw_whole sym loop).mp whole).1
  intro t et xt
  rcases contact_reach sym loop run (rw_align et) with z|⟨_,_,p,h⟩
  · exact z x (sym _ _ xt)
  exact miss (sym _ _ (((fixed _ _ _ p h) x).mpr (sym _ _ xt)))

/-- No column touching e can distinguish two reports of the same
    axial input, including the reports that are silent on both axes. -/
theorem self_hidden (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (de : Q d e) (df : Q d f)
    (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Contact.Agree Q d x o := by
  obtain ⟨a,ea,out⟩ := short_reports sym loop whole rot fe zero de df
  exact test d a a x o de ea (fun _ _ => Iff.rfl)
    (out x ex fx) (out o (fun t _ => zero t) (fun t _ => zero t))

/-- A common contact cannot contact itself under the stationary
    hypothesis. Otherwise the corner would simultaneously leave e
    unchanged and send f to d. Rotation separates those two reports. -/
theorem self_corner (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (fixed : ∀ H G a, sc_pair Q H G → H e a → SameRow Q e a)
    (de : Q d e) (df : Q d f) : ¬ Q d d := by
  intro dd
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨c,dc⟩ := rot.1.left d
  have ce := (rot.1.edge dc fe).mp df
  have ff := (rot.1.edge fe fe).mpr loop
  have fn : sx_quiet Q f n := fun t ft => hs_perp_line rot nf (rw_align ft)
  have fd : LocalStep Q e f f d := ⟨d,de,df,local_hit sym loop zero rot fe de df⟩
  have fail (a : X) (ea : Contact.A Q e a) (same : Contact.Agree Q c f a)
      (step : LocalStep Q e f a e) : False := by
    have compare := test c f a d e ce ea same fd step
    exact rot.2 d c dc d am_unit ((compare c (.inl (fun _ => Iff.rfl))).mpr (sym _ _ ce))
  rcases self_decide sym loop whole n e with ne|miss
  · have fn' : Contact.Agree Q f n e := (frame_directional sym).mpr (fun t ft =>
      ⟨fun h => (fn t ft h).elim,fun h =>
        (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ h)).elim⟩)
    have on' : LocalStep Q e f o n := ⟨d,de,df,local_at_blank sym loop zero rot fe ne fn'⟩
    have oe : LocalStep Q e f o e := ⟨d,de,df,local_origin sym loop zero rot fe⟩
    have dn := test d o o n e de (.inr (fun ⟨t,_,ot⟩ => zero t ot))
      (fun _ _ => Iff.rfl) on' oe
    have ef := rb_shift_meet sym (sym _ _ de) (sym _ _ df)
    have same : Same Q d n f := fun t dt => ((frame_directional sym).mp dn t dt).trans (ef t dt)
    apply fail e (.inl (fun _ => Iff.rfl)) ((frame_directional sym).mpr
      (hs_turn_same rot.1 dc nf fe same))
    exact ⟨d,de,df,(fun _ _ => Iff.rfl),e,f,d,e,.inl (fun _ => Iff.rfl),
      (fun _ _ => Iff.rfl),.inl (fun _ => Iff.rfl),(frame_directional sym).mpr ef,
      de,(frame_directional sym).mpr (rb_shift_meet sym ff df),.inl (fun _ => Iff.rfl),
      (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ de) dd),fun _ _ => Iff.rfl⟩
  have dn := self_hidden sym loop whole rot fe zero test de df
    (self_stationary sym loop whole fixed miss) fn
  obtain ⟨z,oz⟩ := rot.1.left o
  have blank := (rot.1.origin oz).mp zero
  have same := (frame_directional sym).mpr
    (hs_turn_same rot.1 dc nf oz ((frame_directional sym).mp dn))
  exact fail o (.inr (fun ⟨t,_,ot⟩ => zero t ot))
    (fun t ct => (same t ct).trans ⟨fun h => (blank t h).elim,fun h => (zero t h).elim⟩)
    ⟨d,de,df,local_origin sym loop zero rot fe⟩

#print axioms self_decide
#print axioms self_stationary
#print axioms self_hidden
#print axioms self_corner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
