import ParticleTraceCancel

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

/-- To identify the two summands at every input it suffices to find
    a second common reading with distinct gains. Equality of rows at
    each input gives agreement of the entire section graphs. -/
theorem particle_trace_compare (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (diff : ¬ SameRow Q k l)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (sc : SectionSpan Q e o (fun _ => True) K C')
    (sd : SectionSpan Q e o (fun _ => True) K D')
    (eq1 : Equivalent F' (SectionAdd Q A' B')) (eq2 : Equivalent F' (SectionAdd Q C' D'))
    (read : ∀ x a b c d, A' x a → B' x b → C' x c → D' x d →
      ∃ A B C D p, am_mul Q e o k a A ∧ am_mul Q e o l b B ∧
        am_mul Q e o k c C ∧ am_mul Q e o l d D ∧ IntrinsicSum Q A B p ∧ IntrinsicSum Q C D p) :
    Equivalent A' C' ∧ Equivalent B' D' := by
  have both : ∀ x, ∃ a b, A' x a ∧ B' x b ∧ C' x a ∧ D' x b := by
    intro x
    obtain ⟨u,fu⟩ := (particle_span w kc two three sf x).1
    obtain ⟨a,b,ax,bx,ab⟩ := (eq1 x u).mp fu
    obtain ⟨c,d,cx,dx,cd⟩ := (eq2 x u).mp fu
    obtain ⟨_,_,_,_,_,ka,lb,kc',ld,left,right⟩ := read x a b c d ax bx cx dx
    obtain ⟨ac,bd⟩ := particle_trace_cancel w diff ka lb kc' ld ab cd left right
    exact ⟨a,b,ax,bx,particle_section_rows w kc sc cx (am_rev ac),
      particle_section_rows w kc sd dx (am_rev bd)⟩
  constructor
  · intro x z
    obtain ⟨_,_,ax,_,cx,_⟩ := both x
    exact ⟨fun az => particle_section_rows w kc sc cx (particle_section_single w kc two three sa ax az),
      fun cz => particle_section_rows w kc sa ax (particle_section_single w kc two three sc cx cz)⟩
  intro x z
  obtain ⟨_,_,_,bx,_,dx⟩ := both x
  exact ⟨fun bz => particle_section_rows w kc sd dx (particle_section_single w kc two three sb bx bz),
    fun dz => particle_section_rows w kc sb bx (particle_section_single w kc two three sd dx dz)⟩

/-- Compare the two decompositions at the very same pair of moved
    points. Regrouping the readings there yields the trace of each
    summand, and the sum of these traces is common to both proposals. -/
theorem particle_trace_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K R') (dk : TableAction K S') (diff : ¬ SameRow Q k l)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (sc : SectionSpan Q e o (fun _ => True) K C')
    (sd : SectionSpan Q e o (fun _ => True) K D')
    (eq1 : Equivalent F' (SectionAdd Q A' B')) (eq2 : Equivalent F' (SectionAdd Q C' D'))
    (ga : TraceGain Q e o R' S' A' k) (gb : TraceGain Q e o R' S' B' l)
    (gc : TraceGain Q e o R' S' C' k) (gd : TraceGain Q e o R' S' D' l) :
    Equivalent A' C' ∧ Equivalent B' D' := by
  refine particle_trace_compare w kc two three diff sf sa sb sc sd eq1 eq2 ?_
  intro x a b c d ax bx cx dx
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨z,xz⟩ := dk.total x
  obtain ⟨u,fy⟩ := (particle_span w kc two three sf y).1
  obtain ⟨v,fz⟩ := (particle_span w kc two three sf z).1
  obtain ⟨i,j,ay,by',ij⟩ := (eq1 y u).mp fy
  obtain ⟨m,n,az,bz,mn⟩ := (eq1 z v).mp fz
  obtain ⟨I,J,cy,dy,IJ⟩ := (eq2 y u).mp fy
  obtain ⟨U,V,cz,dz,UV⟩ := (eq2 z v).mp fz
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,uv⟩ := add u v
  obtain ⟨A,im⟩ := add i m
  obtain ⟨B,jn⟩ := add j n
  obtain ⟨C,iu⟩ := add I U
  obtain ⟨D,jv⟩ := add J V
  exact ⟨A,B,C,D,p,ga x y z a i m A xy xz ax ay az im,gb x y z b j n B xy xz bx by' bz jn,
    gc x y z c I U C xy xz cx cy cz iu,gd x y z d J V D xy xz dx dy dz jv,
    raq_medial w ij mn im jn uv,raq_medial w IJ UV iu jv uv⟩

/-- Reversal supplies the second reading for the even and odd parts.
    The same reversed point works for both proposed decompositions. -/
theorem particle_trace_parity_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (diff : ¬ SameRow Q e g)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (sc : SectionSpan Q e o (fun _ => True) K C')
    (sd : SectionSpan Q e o (fun _ => True) K D')
    (eq1 : Equivalent F' (SectionAdd Q A' B')) (eq2 : Equivalent F' (SectionAdd Q C' D'))
    (ga : SectionGain Q e o A' g e) (gb : SectionGain Q e o B' g g)
    (gc : SectionGain Q e o C' g e) (gd : SectionGain Q e o D' g g) :
    Equivalent A' C' ∧ Equivalent B' D' := by
  refine particle_trace_compare w kc two three diff sf sa sb sc sd eq1 eq2 ?_
  intro x a b c d ax bx cx dx
  obtain ⟨y,xy,_⟩ := am_total w (an_axis w neg).1 x
  obtain ⟨A,ea,ay⟩ := ga x y a xy ax
  obtain ⟨B,gb',by'⟩ := gb x y b xy bx
  obtain ⟨C,ec,cy⟩ := gc x y c xy cx
  obtain ⟨D,gd',dy⟩ := gd x y d xy dx
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ab⟩ := add A B
  obtain ⟨q,cd⟩ := add C D
  have fp := (eq1 y p).mpr ⟨A,B,ay,by',ab⟩
  have fq := (eq2 y q).mpr ⟨C,D,cy,dy,cd⟩
  have qp := particle_section_single w kc two three sf fq fp
  exact ⟨A,B,C,D,p,ea,gb',ec,gd',ab,(ag_rows w am_refl am_refl qp).mp cd⟩

#print axioms particle_trace_compare
#print axioms particle_trace_unique
#print axioms particle_trace_parity_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
