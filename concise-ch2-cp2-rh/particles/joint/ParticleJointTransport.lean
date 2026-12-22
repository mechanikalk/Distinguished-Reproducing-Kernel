import ParticleTraceReturn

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

/-- Move the section and both motions by one shared comparison
    symmetry. The ray multiplier cancels from the fixed-section test.
    For arbitrary transported readings the trace equation is unchanged. -/
theorem particle_joint_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (sj : SectionSpan Q e o (fun _ => True) K J')
    (move : SharedRay Q e o K L H' J')
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (keep : SectionMove R' H' H') :
    ∃ T' U' V', TableAction K T' ∧ TableAction L T' ∧ TableAction K U' ∧ TableAction K V' ∧
      (∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) ∧ SectionMove U' J' J' ∧
      (∃ a, (¬ SameRow Q a o) ∧ ∀ x y u v, T' x y → H' x u → J' y v → am_mul Q e o a u v) ∧
      ∀ F' G', SectionMove T' F' G' → ∀ p,
        TraceGain Q e o R' S' F' p ↔ TraceGain Q e o U' V' G' p := by
  obtain ⟨T',a,kt,lt,live,read⟩ := move
  let U' := Chain (Chain (Reverse T') R') T'
  let V' := Chain (Chain (Reverse T') S') T'
  have inv := hs_action_reverse kt
  have pull : ∀ {W' : X → X → Prop} {x i j}, TableAction K W' → T' x i →
      Chain (Chain (Reverse T') W') T' i j → ∃ y, W' x y ∧ T' y j := by
    rintro W' x i j kw xi ⟨y,⟨p,pi,py⟩,yj⟩
    have px := (hs_action_linear w kc lp inv).2.1 (x:=i) (y:=p) (u:=x) pi xi
    exact ⟨y,kw.respects ((hs_point_rows w kc lp p x).2.mp px) am_refl py,yj⟩
  refine ⟨T',U',V',kt,lt,action_chain (action_chain inv ck) kt,
    action_chain (action_chain inv dk) kt,?_,?_,⟨a,live,read⟩,?_⟩
  · intro i j k ij ik
    obtain ⟨x,xi⟩ := kt.onto i
    obtain ⟨y,xy,yj⟩ := pull ck xi ij
    obtain ⟨z,xz,zk⟩ := pull dk xi ik
    exact (hs_action_linear w kc lp kt).2.2.1 yj zk xi (back x y z xy xz)
  · rintro i j ⟨y,⟨x,xi,xy⟩,yj⟩ b
    obtain ⟨u,hx⟩ := (particle_span w kc two three sh x).1
    have hy := (keep xy u).mp hx
    obtain ⟨p,ji⟩ := (particle_span w kc two three sj i).1
    obtain ⟨q,jj⟩ := (particle_span w kc two three sj j).1
    have pq := am_congr w (read x i u p xi hx ji) (read y j u q yj hy jj) am_refl am_refl
    have jp := particle_section_rows w kc sj jj (am_rev pq)
    exact ⟨fun ib => particle_section_rows w kc sj jp (particle_section_single w kc two three sj ji ib),
      fun jb => particle_section_rows w kc sj ji (particle_section_single w kc two three sj jp jb)⟩
  intro F' G' fg p
  constructor
  · intro hf i j k b c d s ij ik gi gj gk cd
    obtain ⟨x,xi⟩ := kt.onto i
    obtain ⟨y,xy,yj⟩ := pull ck xi ij
    obtain ⟨z,xz,zk⟩ := pull dk xi ik
    exact hf x y z b c d s xy xz ((fg xi b).mpr gi) ((fg yj c).mpr gj) ((fg zk d).mpr gk) cd
  intro hg x y z b c d s xy xz fx fy fz cd
  obtain ⟨i,xi⟩ := kt.total x
  obtain ⟨j,yj⟩ := kt.total y
  obtain ⟨k,zk⟩ := kt.total z
  exact hg i j k b c d s ⟨y,⟨x,xi,xy⟩,yj⟩ ⟨z,⟨x,xi,xz⟩,zk⟩
    ((fg xi b).mp fx) ((fg yj c).mp fy) ((fg zk d).mp fz) cd

#print axioms particle_joint_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
