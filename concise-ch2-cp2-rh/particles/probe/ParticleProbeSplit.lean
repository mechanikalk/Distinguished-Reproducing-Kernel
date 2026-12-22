import ParticleCovarianceReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K : X → X → X → Prop}
variable {e o f g r t : X}
variable {R' S' H' A' B' : X → X → Prop}

/-- For a sum of two readings with distinct trace gains, the whole
    has either gain exactly when the other component vanishes. The
    zero reading is included in both equivalences. -/
theorem particle_probe_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (kr : TableAction K R') (ks : TableAction K S') (diff : ¬ SameRow Q g r)
    (ph : PowerSpace Q e o K r H') (pa : PowerSpace Q e o K r A')
    (pb : PowerSpace Q e o K r B') (eq : Equivalent H' (SectionAdd Q A' B'))
    (left : TraceGain Q e o R' S' A' g) (right : TraceGain Q e o R' S' B' r) :
    (TraceGain Q e o R' S' H' g ↔ ∀ x, B' x o) ∧
    (TraceGain Q e o R' S' H' r ↔ ∀ x, A' x o) := by
  have add := (an_group w).reversible.toProbeSum.total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have atPoint : ∀ x, (TraceGain Q e o R' S' H' g → B' x o) ∧
      (TraceGain Q e o R' S' H' r → A' x o) := by
    intro x
    obtain ⟨y,xy⟩ := kr.total x
    obtain ⟨z,xz⟩ := ks.total x
    obtain ⟨u,xu⟩ := (particle_span w kc two three ph.1 x).1
    obtain ⟨m,ym⟩ := (particle_span w kc two three ph.1 y).1
    obtain ⟨n,zn⟩ := (particle_span w kc two three ph.1 z).1
    obtain ⟨a,b,xa,xb,ab⟩ := (eq x u).mp xu
    obtain ⟨i,j,yi,yj,ij⟩ := (eq y m).mp ym
    obtain ⟨p,q,zp,zq,pq⟩ := (eq z n).mp zn
    obtain ⟨A,ip⟩ := add i p
    obtain ⟨B,jq⟩ := add j q
    obtain ⟨s,mn⟩ := add m n
    have ga := left x y z a i p A xy xz xa yi zp ip
    have rb := right x y z b j q B xy xz xb yj zq jq
    have AB := raq_medial w ij pq ip jq mn
    constructor
    · intro gain
      have gu := gain x y z u m n s xy xz xu ym zn mn
      have bo := (particle_trace_cancel w diff ga rb gu (am_zero_right w (ad_axis w rb))
        ab (zero u).2 AB (zero s).2).2
      exact particle_section_rows w kc pb.1 xb bo
    intro gain
    have ru := gain x y z u m n s xy xz xu ym zn mn
    have ao := (particle_trace_cancel w diff ga rb (am_zero_right w (ad_axis w ga)) ru
      ab (zero u).1 AB (zero s).1).1
    exact particle_section_rows w kc pa.1 xa ao
  refine ⟨⟨fun gain x => (atPoint x).1 gain,?_⟩,⟨fun gain x => (atPoint x).2 gain,?_⟩⟩
  · intro vanish
    have read : ∀ x u, H' x u → A' x u := by
      intro x u xu
      obtain ⟨a,b,xa,xb,ab⟩ := (eq x u).mp xu
      have bo := particle_section_single w kc two three pb.1 xb (vanish x)
      exact particle_section_rows w kc pa.1 xa ((rc_add_zero w bo).mp ab)
    intro x y z a b c d xy xz xa yb zc bc
    exact left x y z a b c d xy xz (read x a xa) (read y b yb) (read z c zc) bc
  intro vanish
  have read : ∀ x u, H' x u → B' x u := by
    intro x u xu
    obtain ⟨a,b,xa,xb,ab⟩ := (eq x u).mp xu
    have ao := particle_section_single w kc two three pa.1 xa (vanish x)
    exact particle_section_rows w kc pb.1 xb ((rc_add_zero w ao).mp (an_swap w ab))
  intro x y z a b c d xy xz xa yb zc bc
  exact right x y z a b c d xy xz (read x a xa) (read y b yb) (read z c zc) bc

#print axioms particle_probe_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
