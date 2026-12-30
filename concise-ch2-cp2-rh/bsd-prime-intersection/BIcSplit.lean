import BSxReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Keep the original coefficient exactly once at each multiple of u. -/
theorem bic_test (w : rw_marked Q e o f M D P) (hu : rc_count Q e o u) :
    BFsTest Q e o (CountDvd Q e o u) :=
  ⟨fun _ hn _ => cd_decide w hu hn,fun _ _ _ _ nm =>
    ⟨fun hit => cd_move w hit am_refl nm,fun hit => cd_move w hit am_refl (am_rev nm)⟩⟩

/-- A new prime does not affect membership in the old intersection. -/
theorem bic_stable (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hp : CountPrime Q e o p) (new : ¬ CountDvd Q e o p u) :
    BFsStable Q e o p (CountDvd Q e o u) := by
  intro n m hn _ pn
  constructor
  · exact fun hit => cd_trans w hit ⟨p,hp.1,aq_comm w pn (cd_axis w hn)⟩
  rintro ⟨k,hk,uk⟩
  obtain ⟨b,hb,pb⟩ := (count_euclid w hp hu hk uk ⟨n,hn,pn⟩).resolve_left new
  obtain ⟨a,_,ub⟩ := cd_mul w hu hb
  have an' := (am_cancel w hp.2.1 (packet_commute w ub pb uk) pn).mpr am_refl
  exact ⟨b,hb,am_move w ub am_refl am_refl an'⟩

/-- The intersection keeps all higher powers. It does not select just
    the first occurrence of p or require the remaining factor to be prime. -/
theorem bic_intersect (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hp : CountPrime Q e o p) (new : ¬ CountDvd Q e o p u)
    (pu : am_mul Q e o p u v) :
    CountDvd Q e o v n ↔ CountDvd Q e o u n ∧ CountDvd Q e o p n := by
  constructor
  · exact fun h => ⟨cd_trans w ⟨p,hp.1,aq_comm w pu (cd_axis w hu)⟩ h,
      cd_trans w ⟨u,hu,pu⟩ h⟩
  rintro ⟨⟨m,hm,um⟩,pn⟩
  obtain ⟨b,hb,pb⟩ := (count_euclid w hp hu hm um pn).resolve_left new
  exact ⟨b,hb,am_compose w (aq_comm w pu (cd_axis w hu)) pb um⟩

/-- At a new prime, the old intersection splits into the cut and the
    enlarged intersection. This is a signed equality before any passes. -/
theorem bic_add (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hu : rc_count Q e o u) (hp : CountPrime Q e o p) (new : ¬ CountDvd Q e o p u)
    (pu : am_mul Q e o p u v) :
    ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      BFsKeep Q o (CountDvd Q e o u) (BSpCut Q e o p F) n x →
      BFsKeep Q o (CountDvd Q e o v) F n y →
      BFsKeep Q o (CountDvd Q e o u) F n z → IntrinsicSum Q x y z := by
  intro n x y z hn nn cut more old
  have split := bic_intersect (n:=n) w hu hp new pu
  rcases cd_decide w hu hn with un|miss
  · have orig := (old.resolve_right (fun no => no.1 un)).2
    have read := (cut.resolve_right (fun no => no.1 un)).2
    rcases cd_decide w hp.1 hn with pn|no
    · have xo := (read.resolve_right (fun h => h.1 pn)).2
      have fy := (more.resolve_right (fun h => h.1 (split.mpr ⟨un,pn⟩))).2
      exact an_swap w ((rc_add_zero w xo).mpr (data.2.2 n n y z hn nn am_refl fy orig))
    have yo := (more.resolve_left (fun h => no (split.mp h.1).2)).2
    have fx := (read.resolve_left (fun h => no h.1)).2
    exact (rc_add_zero w yo).mpr (data.2.2 n n x z hn nn am_refl fx orig)
  have xo := (cut.resolve_left (fun h => miss h.1)).2
  have yo := (more.resolve_left (fun h => miss (split.mp h.1).1)).2
  have zo := (old.resolve_left (fun h => miss h.1)).2
  exact (rc_add_zero w yo).mpr (am_trans xo (am_rev zo))

#print axioms bic_test
#print axioms bic_stable
#print axioms bic_intersect
#print axioms bic_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
