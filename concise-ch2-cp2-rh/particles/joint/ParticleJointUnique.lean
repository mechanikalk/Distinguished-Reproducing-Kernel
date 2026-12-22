import ParticleJointSplit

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

/-- A sum of four orders has exactly those scaling coefficients on every
    ray. In particular a competing sum need not supply a ray certificate. -/
theorem particle_joint_ray (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pa : PowerSpace Q e o K o A') (pb : PowerSpace Q e o K e B')
    (pc : PowerSpace Q e o K r C') (pd : PowerSpace Q e o K t D')
    (eq : Equivalent F' (SectionAdd Q (SectionAdd Q A' C') (SectionAdd Q B' D'))) :
    RayParts Q e o F' A' B' C' D' := by
  obtain ⟨G',sg,parts⟩ := (particle_direct_sum w kc two three).2 A' B' C' D'
    pa.1 pb.1 pc.1 pd.1 pa.2 pb.2 pc.2 pd.2
  have sum := particle_parts_sum w kc two three sg pa.1 pb.1 pc.1 pd.1 parts
  intro x a b c d law
  exact parts x a b c d (fun s y z sy gy => law s y z sy ((eq y z).mpr ((sum y z).mp gy)))

/-- Compare arbitrary proposed sums first by scaling, then by both
    neighbors at once. Agreement holds separately in all six slots. -/
theorem particle_joint_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (left : JointParts Q e o r t g h K R' S' F' A' B' C' D' U' V')
    (right : JointParts Q e o r t g h K R' S' F' G' H' I' J' W' Z') :
    Equivalent A' G' ∧ Equivalent B' H' ∧ Equivalent C' I' ∧ Equivalent D' J' ∧
      Equivalent U' W' ∧ Equivalent V' Z' := by
  obtain ⟨pa,pb,pc,pd,pu,pv,eq⟩ := left
  obtain ⟨pg,ph,pi,pj,pw,pz,sum⟩ := right
  have square := (particle_power_space w kc lp r).2.1.2
  have cube := (particle_power_space w kc lp t).2.1.2
  have cd := square _ _ pc.1 pd.1
  have ij := square _ _ pi.1 pj.1
  have uv := cube _ _ pu.1 pv.1
  have wz := cube _ _ pw.1 pz.1
  obtain ⟨ag,bh,sq,cb⟩ := particle_parts_unique w kc two three sf
    pa.1.1 pb.1.1 cd.1 uv.1 pg.1.1 ph.1.1 ij.1 wz.1
    (particle_joint_ray w kc two three pa.1 pb.1 cd uv eq)
    (particle_joint_ray w kc two three pg.1 ph.1 ij wz sum)
  obtain ⟨rg,he,_⟩ := particle_trace_distinct w two three neg opp
  obtain ⟨ci,dj⟩ := particle_trace_unique w kc two three ck dk rg cd.1
    pc.1.1 pd.1.1 pi.1.1 pj.1.1 (fun _ _ => Iff.rfl) sq pc.2 pd.2 pi.2 pj.2
  exact ⟨ag,bh,ci,dj,particle_trace_unique w kc two three ck dk he uv.1
    pu.1.1 pv.1.1 pw.1.1 pz.1.1 (fun _ _ => Iff.rfl) cb pu.2 pv.2 pw.2 pz.2⟩

theorem particle_joint_decompose (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (inv : ∀ x y, R' x y ↔ S' y x) :
    ∀ F', SectionSpan Q e o (fun _ => True) K F' →
      ∃ A' B' C' D' U' V', JointParts Q e o r t g h K R' S' F' A' B' C' D' U' V' ∧
        ∀ G' H' I' J' W' Z', JointParts Q e o r t g h K R' S' F' G' H' I' J' W' Z' →
          Equivalent A' G' ∧ Equivalent B' H' ∧ Equivalent C' I' ∧ Equivalent D' J' ∧
          Equivalent U' W' ∧ Equivalent V' Z' := by
  intro F' sf
  obtain ⟨A',B',C',D',U',V',parts⟩ := particle_joint_split w kc lp two three neg opp ck dk back inv sf
  exact ⟨A',B',C',D',U',V',parts,
    fun _ _ _ _ _ _ other => particle_joint_unique w kc lp two three neg opp ck dk sf parts other⟩

#print axioms particle_joint_ray
#print axioms particle_joint_unique
#print axioms particle_joint_decompose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
