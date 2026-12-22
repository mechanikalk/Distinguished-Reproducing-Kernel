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

/-- Compare the trace equation at the original and reversed inputs.
    Both motions commute with reversal. The even and odd parts receive
    different signs, so cancellation recovers each equation separately. -/
theorem particle_trace_inherit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (diff : ¬ SameRow Q e g)
    (ck : TableAction K R') (dk : TableAction K S')
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (eq : Equivalent F' (SectionAdd Q A' B'))
    (even : SectionGain Q e o A' g e) (odd : SectionGain Q e o B' g g)
    (hf : TraceGain Q e o R' S' F' h) :
    TraceGain Q e o R' S' A' h ∧ TraceGain Q e o R' S' B' h := by
  have add := (an_group w).reversible.toProbeSum.total
  have read : ∀ {x y z a b u v p q m n}, R' x y → S' x z →
      A' x a → A' y u → A' z v → B' x b → B' y p → B' z q →
      IntrinsicSum Q u v m → IntrinsicSum Q p q n →
      ∃ c d, IntrinsicSum Q a b c ∧ IntrinsicSum Q m n d ∧ am_mul Q e o h c d := by
    intro x y z a b u v p q m n xy xz ax ay az bx by' bz uv pq
    obtain ⟨c,ab⟩ := add a b
    obtain ⟨d,mn⟩ := add m n
    obtain ⟨i,up⟩ := add u p
    obtain ⟨j,vq⟩ := add v q
    exact ⟨c,d,ab,mn,hf x y z c i j d xy xz ((eq x c).mpr ⟨a,b,ax,bx,ab⟩)
      ((eq y i).mpr ⟨u,p,ay,by',up⟩) ((eq z j).mpr ⟨v,q,az,bz,vq⟩)
      (raq_medial w uv pq up vq mn)⟩
  have both : ∀ {x y z a b u v p q m n}, R' x y → S' x z →
      A' x a → A' y u → A' z v → B' x b → B' y p → B' z q →
      IntrinsicSum Q u v m → IntrinsicSum Q p q n →
      am_mul Q e o h a m ∧ am_mul Q e o h b n := by
    intro x y z a b u v p q m n xy xz ax ay az bx by' bz uv pq
    obtain ⟨_,_,ab,mn,hc⟩ := read xy xz ax ay az bx by' bz uv pq
    have rg := (an_axis w neg).1
    obtain ⟨x',gx,_⟩ := am_total w rg x
    obtain ⟨y',xy'⟩ := ck.total x'
    obtain ⟨z',xz'⟩ := dk.total x'
    have gy := (hs_action_linear w kc lp ck).2.2.2 xy xy' gx
    have gz := (hs_action_linear w kc lp dk).2.2.2 xz xz' gx
    obtain ⟨_,ea,ax'⟩ := even x x' a gx ax
    obtain ⟨_,eu,ay'⟩ := even y y' u gy ay
    obtain ⟨_,ev,az'⟩ := even z z' v gz az
    obtain ⟨_,gb,bx'⟩ := odd x x' b gx bx
    obtain ⟨_,gp,by''⟩ := odd y y' p gy by'
    obtain ⟨_,gq,bz'⟩ := odd z z' q gz bz
    obtain ⟨_,gn,_⟩ := am_total w rg n
    obtain ⟨_,_,ab',mn',hc'⟩ := read xy' xz' ax' ay' az' bx' by'' bz'
      (ag_distrib w uv eu ev am_one_left) (ag_distrib w pq gp gq gn)
    obtain ⟨_,ha,_⟩ := am_total w (ad_axis w hc) a
    obtain ⟨s,hb,_⟩ := am_total w (ad_axis w hc) b
    obtain ⟨_,gs,_⟩ := am_total w rg s
    have obs := ag_distrib w ab' (raq_cross w ea ha am_one_left) (raq_cross w gb hb gs) hc'
    have rows := particle_trace_cancel w diff am_one_left gs am_one_left gn
      (ag_distrib w ab ha hb hc) mn obs mn'
    exact ⟨am_move w ha am_refl am_refl rows.1,am_move w hb am_refl am_refl rows.2⟩
  have inputs : ∀ x, ∃ a b, A' x a ∧ B' x b := by
    intro x
    obtain ⟨c,fc⟩ := (particle_span w kc two three sf x).1
    obtain ⟨a,b,ax,bx,_⟩ := (eq x c).mp fc
    exact ⟨a,b,ax,bx⟩
  constructor
  · intro x y z a u v m xy xz ax ay az uv
    obtain ⟨_,_,_,bx⟩ := inputs x
    obtain ⟨p,by'⟩ := (particle_span w kc two three sb y).1
    obtain ⟨q,bz⟩ := (particle_span w kc two three sb z).1
    obtain ⟨_,pq⟩ := add p q
    exact (both xy xz ax ay az bx by' bz uv pq).1
  intro x y z b p q n xy xz bx by' bz pq
  obtain ⟨_,_,ax,_⟩ := inputs x
  obtain ⟨u,ay⟩ := (particle_span w kc two three sa y).1
  obtain ⟨v,az⟩ := (particle_span w kc two three sa z).1
  obtain ⟨_,uv⟩ := add u v
  exact (both xy xz ax ay az bx by' bz uv pq).2

#print axioms particle_trace_inherit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
