import SignedShiftSite

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

local notation "FivePt" => Option (Bool × Bool)

/-- Every point has a corner, yet two transverse candidates at
    f disagree on a live direction. The site has distinct axes,
    a perpendicular symmetry, and every live point contacts itself. -/
theorem hs_shift_five :
    ∃ (Q : FivePt → FivePt → Prop) (e o f : FivePt) (R : FivePt → FivePt → Prop),
      hs_shift_site Q e o f R ∧
      (∀ x, Origin Q x ∨ Q x x) ∧ (∀ x, ∃ y, hs_shift_corner Q e o f x y) ∧
      ¬ ∃ y, hs_shift_point Q e o f f y := by
  let o : FivePt := none
  let e : FivePt := some (false,false)
  let f : FivePt := some (true,false)
  let c : FivePt := some (false,true)
  let d : FivePt := some (true,true)
  -- Explicit eliminators keep this finite table independent of the
  -- elaborator's shared sparse pattern matcher and its bitwise arithmetic.
  let bit (x y : FivePt) : Bool :=
    Option.casesOn (motive := fun _ => Bool) x false fun p =>
      Option.casesOn (motive := fun _ => Bool) y false fun q =>
        (!(Bool.xor p.1 q.1)) || Bool.xor p.2 q.2
  let Q (x y : FivePt) := bit x y = true
  have zero : Origin Q o := by
    intro x h
    cases x <;> exact Bool.noConfusion h
  have sym : ∀ x y, Q x y → Q y x := by
    rintro (_|⟨p,q⟩) (_|⟨r,t⟩)
    · exact fun h => h
    · exact fun h => h
    · exact fun h => h
    cases p <;> cases q <;> cases r <;> cases t <;> exact fun h => h
  have loop : ∀ x, Origin Q x ∨ Q x x := by
    rintro (_|⟨p,q⟩)
    · exact .inl zero
    cases p <;> cases q <;> exact .inr rfl
  have common : ∀ x y, ¬ Origin Q x → ¬ Origin Q y → ∃ k, Q x k ∧ Q y k := by
    rintro (_|⟨p,q⟩) (_|⟨r,t⟩) nx ny
    · exact (nx zero).elim
    · exact (nx zero).elim
    · exact (ny zero).elim
    cases p <;> cases q <;> cases r <;> cases t <;>
      first | exact ⟨e,rfl,rfl⟩ | exact ⟨f,rfl,rfl⟩ | exact ⟨c,rfl,rfl⟩
  let g (a b : Bool) (x : FivePt) : FivePt :=
    Option.casesOn (motive := fun _ => FivePt) x none fun p =>
      some (Bool.xor a p.1,Bool.xor b p.2)
  have twice (a p : Bool) : Bool.xor a (Bool.xor a p) = p := by
    cases a <;> cases p <;> rfl
  have cancel (a p q : Bool) :
      Bool.xor (Bool.xor a p) (Bool.xor a q) = Bool.xor p q := by
    cases a <;> cases p <;> cases q <;> rfl
  have bridge (a b : Bool) : Bridge Q Q (fun x y => g a b x = y) := by
    refine ⟨fun x => ⟨_,rfl⟩,?_,?_⟩
    · rintro (_|⟨p,q⟩)
      · exact ⟨none,rfl⟩
      exact ⟨g a b (some (p,q)),congrArg some (Prod.ext (twice a p) (twice b q))⟩
    rintro x y _ _ rfl rfl
    have same : bit (g a b x) (g a b y) = bit x y := by
      rcases x with _|⟨p,q⟩ <;> rcases y with _|⟨r,t⟩
      · rfl
      · rfl
      · rfl
      exact (congrArg (fun u => (!u) || Bool.xor (Bool.xor b q) (Bool.xor b t))
        (cancel a p r)).trans (congrArg (fun v => (!(Bool.xor p r)) || v) (cancel b q t))
    exact ⟨fun h => same.trans h,fun h => same.symm.trans h⟩
  let R (x y : FivePt) := g true false x = y
  have rot : hs_perp_motion Q R := by
    refine ⟨bridge true false,?_⟩
    intro x u xu y yx yu
    change g true false x = u at xu
    cases xu
    have nx : ¬ Origin Q x :=
      fun h => (Bridge.origin (bridge true false) (x := x) rfl).mp h y (sym _ _ yu)
    obtain ⟨t,yt,xt⟩ := common y x (fun h => h _ yu) nx
    have hit := (ge_touch yx yt xt _).mp yu
    rcases x with _|⟨p,q⟩
    · exact nx zero
    cases p <;> cases q <;> exact Bool.noConfusion hit
  have off : ¬ Aligned Q e f := fun al => Bool.noConfusion
    ((ge_touch (x := e) (y := f) (t := c) al rfl rfl f).mpr rfl)
  have cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x := by
    rintro (_|⟨p,q⟩)
    · exact .inr (rw_align (.inr (fun ⟨k,_,h⟩ => zero k h)))
    cases p <;> cases q
    · exact .inr (rw_align (.inl rfl))
    · exact .inl ⟨f,.inl rfl,rfl⟩
    · exact .inl ⟨f,.inl rfl,rfl⟩
    exact .inl ⟨f,.inl rfl,rfl⟩
  have turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
    rintro (_|⟨p,q⟩) h
    · exact (zero e h).elim
    refine ⟨e,_,bridge p q,?_,rw_align (.inl rfl)⟩
    cases p <;> cases q <;> rfl
  have test : hs_interchange Q e := by
    apply hs_orbit_of_roots
    intro x ex
    have miss : ¬ Q x f := rot.2 e f rfl x (total_aligned_flip ex)
    rcases x with _|⟨p,q⟩
    · exact .inl zero
    cases p <;> cases q
    · exact .inr ⟨Eq,Eq,e,sc_refl Q,rfl,rfl⟩
    · exact (miss rfl).elim
    · exact (miss rfl).elim
    exact (miss rfl).elim
  have site : hs_shift_site Q e o f R := ⟨sym,zero,rot,rfl,off,cover,turn,test⟩
  have localRead {k x y : FivePt} (nk : ¬ Origin Q k)
      (eq : bit x k = bit y k) : Same Q k x y := by
    intro t r
    rcases r with h|miss
    · cases h
      exact ⟨fun h => eq.symm.trans h,fun h => eq.trans h⟩
    have blank : Origin Q t := fun u hit => miss (common k t nk (fun z => z u hit))
    exact ⟨fun h => (blank x (sym _ _ h)).elim,fun h => (blank y (sym _ _ h)).elim⟩
  have candidate {x y : FivePt} (eq : bit x f = bit y f)
      (check : ∀ k, ¬ Q x k → bit e k = bit y k) : hs_shift_corner Q e o f x y :=
    ⟨localRead (fun h => h f rfl) eq,fun k nk low =>
      localRead nk (check k (fun h => zero k ((low k (.inl rfl)).mpr h)))⟩
  have fc : hs_shift_corner Q e o f f c := by
    apply candidate (x := f) (y := c) rfl
    rintro (_|⟨p,q⟩) h
    · rfl
    cases p <;> cases q <;> first | rfl | exact (h rfl).elim
  have fd : hs_shift_corner Q e o f f d := by
    apply candidate (x := f) (y := d) rfl
    rintro (_|⟨p,q⟩) h
    · rfl
    cases p <;> cases q <;> first | rfl | exact (h rfl).elim
  refine ⟨Q,e,o,f,R,site,loop,?_,?_⟩
  · rintro (_|⟨p,q⟩)
    · exact ⟨e,(hs_shift_start (hs_local_site site)).1⟩
    cases p <;> cases q
    · exact ⟨e,candidate rfl (fun _ _ => rfl)⟩
    · refine ⟨f,candidate rfl ?_⟩
      rintro (_|⟨a,b⟩) h
      · rfl
      cases a <;> cases b <;> first | rfl | exact (h rfl).elim
    · exact ⟨c,fc⟩
    refine ⟨f,candidate rfl ?_⟩
    rintro (_|⟨a,b⟩) h
    · rfl
    cases a <;> cases b <;> first | rfl | exact (h rfl).elim
  rintro ⟨y,fy⟩
  have nc : ¬ Origin Q c := fun h => h c rfl
  have yc := fy.2 f c off fc c nc (fun _ _ => Iff.rfl)
  have yd := fy.2 f d off fd c nc (fun _ _ => Iff.rfl)
  exact Bool.noConfusion ((yd c (.inl rfl)).mp ((yc c (.inl rfl)).mpr rfl))

#print axioms hs_shift_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
