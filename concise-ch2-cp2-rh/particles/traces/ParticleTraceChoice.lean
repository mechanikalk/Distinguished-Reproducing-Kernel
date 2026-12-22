import ParticleTraceCancel
import ParticleTraceStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- A live sum with a single trace gain takes that gain from one of
    its two components. Read the trace at both images and add again.
    The two successive sums distinguish the contributions even when
    one of the individual gains is zero. -/
theorem particle_trace_choice (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S') (diff : ¬ SameRow Q k l)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (eq : Equivalent F' (SectionAdd Q A' B'))
    (ga : TraceGain Q e o R' S' A' k) (gb : TraceGain Q e o R' S' B' l)
    (hf : TraceGain Q e o R' S' F' h) (fx : F' x u) (live : ¬ SameRow Q u o) :
    SameRow Q h k ∨ SameRow Q h l := by
  have add := (an_group w).reversible.toProbeSum.total
  have read : ∀ x a b u, A' x a → B' x b → F' x u →
      ∃ A B s, am_mul Q e o k a A ∧ am_mul Q e o l b B ∧
        am_mul Q e o h u s ∧ IntrinsicSum Q A B s := by
    intro x a b u ax bx fu
    obtain ⟨y,xy⟩ := ck.total x
    obtain ⟨z,xz⟩ := dk.total x
    obtain ⟨m,fy⟩ := (particle_span w kc two three sf y).1
    obtain ⟨n,fz⟩ := (particle_span w kc two three sf z).1
    obtain ⟨i,j,ay,by',ij⟩ := (eq y m).mp fy
    obtain ⟨p,q,az,bz,pq⟩ := (eq z n).mp fz
    obtain ⟨A,ip⟩ := add i p
    obtain ⟨B,jq⟩ := add j q
    obtain ⟨s,mn⟩ := add m n
    exact ⟨A,B,s,ga x y z a i p A xy xz ax ay az ip,gb x y z b j q B xy xz bx by' bz jq,
      hf x y z u m n s xy xz fu fy fz mn,raq_medial w ij pq ip jq mn⟩
  obtain ⟨a,b,ax,bx,ab⟩ := (eq x u).mp fx
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨z,xz⟩ := dk.total x
  obtain ⟨m,fy⟩ := (particle_span w kc two three sf y).1
  obtain ⟨n,fz⟩ := (particle_span w kc two three sf z).1
  obtain ⟨i,j,ay,by',ij⟩ := (eq y m).mp fy
  obtain ⟨p,q,az,bz,pq⟩ := (eq z n).mp fz
  obtain ⟨A,ip⟩ := add i p
  obtain ⟨B,jq⟩ := add j q
  obtain ⟨s,mn⟩ := add m n
  have ka := ga x y z a i p A xy xz ax ay az ip
  have lb := gb x y z b j q B xy xz bx by' bz jq
  have hu := hf x y z u m n s xy xz fx fy fz mn
  have AB := raq_medial w ij pq ip jq mn
  obtain ⟨I,J,Y,ki,lj,hm,IJ⟩ := read y i j m ay by' fy
  obtain ⟨U,V,Z,kp,lq,hn,UV⟩ := read z p q n az bz fz
  obtain ⟨C,iu⟩ := add I U
  obtain ⟨D,jv⟩ := add J V
  obtain ⟨v,yz⟩ := add Y Z
  have kA := particle_merge w ip ki kp iu
  have lB := particle_merge w jq lj lq jv
  have hs := particle_merge w mn hm hn yz
  have CD := raq_medial w IJ UV iu jv yz
  have rh := ad_axis w hu
  obtain ⟨c,ha,_⟩ := am_total w rh a
  obtain ⟨d,hb,_⟩ := am_total w rh b
  obtain ⟨_,hA,_⟩ := am_total w rh A
  obtain ⟨_,hB,_⟩ := am_total w rh B
  obtain ⟨ca,db⟩ := particle_trace_cancel w diff
    (particle_trace_commute w ka ha hA) (particle_trace_commute w lb hb hB) kA lB
    (ag_distrib w ab ha hb hu) AB (ag_distrib w AB hA hB hs) CD
  rcases ro_cases w a with ao|na
  · have nb : ¬ SameRow Q b o := by
      intro bo
      exact live (am_trans (am_rev ((rc_add_zero w bo).mp ab)) ao)
    have rb := particle_section_aligned w kc sb bx
    exact .inr ((am_cancel w nb (aq_comm w hb rb) (aq_comm w lb rb)).mpr db)
  have ra := particle_section_aligned w kc sa ax
  exact .inl ((am_cancel w na (aq_comm w ha ra) (aq_comm w ka ra)).mpr ca)

#print axioms particle_trace_choice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
