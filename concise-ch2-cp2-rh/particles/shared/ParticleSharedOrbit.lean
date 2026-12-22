import ParticleSharedCube

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' E' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The cube is a complete invariant of a cycle with no preferred
    starting graph. Its conjugate decides whether exchange stays inside. -/
theorem particle_shared_orbit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (mm : am_mul Q e o m m n) (R' F' G' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let apart := fun (H' I' : X → X → Prop) =>
      (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
    let mirror := fun (H' C' : X → X → Prop) =>
      ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
    let sameCube := fun (H' C' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ C' e k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    let closes := fun (H' : X → X → Prop) =>
      ∃ i k q, H' e i ∧ am_star Q e o i k ∧ hs_cube Q e o i q ∧ hs_cube Q e o k q
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ i, (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e) ↔
      ∃ H' I' J', cycle H' I' J' ∧ read H' I' J' ∧ H' e i ∧
        ∀ A' B' C', cycle A' B' C' → read A' B' C' → A' e i →
          Equivalent H' A' ∧ Equivalent I' B' ∧ Equivalent J' C') →
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      read I' J' H' ∧ read J' H' I' ∧
      TableAction L (AreaOutput Q e o f H') ∧ TableAction L (AreaOutput Q e o f I') ∧
      TableAction L (AreaOutput Q e o f J')) →
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
        am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
        ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
        apart H' I' ∧ apart I' J' ∧ apart J' H') →
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      (∀ C', exactGraph C' → (sameCube H' C' ↔
        Equivalent H' C' ∨ Equivalent I' C' ∨ Equivalent J' C')) ∧
      (closes H' ↔ mirror H' H' ∨ mirror H' I' ∨ mirror H' J')) := by
  intro cycle read exactGraph apart mirror sameCube closes equation image rotate six H' I' J' orbit hit
  obtain ⟨i,c,h,ei,ec,eh,mi,mc,_,ni,_⟩ := six H' I' J' orbit hit
  obtain ⟨goodI,goodJ,_⟩ := rotate H' I' J' orbit hit
  obtain ⟨ph,pi,pj,ih,ji,hj⟩ := orbit
  have orbit : cycle H' I' J' := ⟨ph,pi,pj,ih,ji,hj⟩
  have hH : exactGraph H' := ⟨I',J',orbit,hit⟩
  have hI : exactGraph I' := ⟨J',H',⟨pi,pj,ph,ji,hj,ih⟩,goodI⟩
  have hJ : exactGraph J' := ⟨H',I',⟨pj,ph,pi,hj,ih,ji⟩,goodJ⟩
  have single := fun {a b : X} (ea : H' e a) (eb : H' e b) =>
    particle_section_single w kc two three ph.1 ea eb
  have rows : ∀ u k, H' e u → Aligned Q e k →
      ((∃ q, hs_cube Q e o u q ∧ hs_cube Q e o k q) ↔
        SameRow Q i k ∨ SameRow Q c k ∨ SameRow Q h k) := by
    intro u k eu rk
    have ui := single eu ei
    have mu := am_move w mi am_refl (am_rev ui) am_refl
    have nu : ¬ SameRow Q u o := fun uo => ni (am_trans (am_rev ui) uo)
    refine (particle_shared_three w roots mm mu mc nu (particle_section_aligned w kc ph.1 eu) rk).trans ?_
    exact ⟨fun h => h.elim (fun uk => .inl (am_trans (am_rev ui) uk)) (fun a => .inr a),
      fun h => h.elim (fun ik => .inl (am_trans ui ik)) (fun a => .inr a)⟩
  have graphs : ∀ A' B' a b, exactGraph A' → exactGraph B' → A' e a → B' e b →
      (SameRow Q a b ↔ Equivalent A' B') := by
    rintro A' B' a b ⟨Z',D',ca,ga⟩ ⟨U',V',cb,gb⟩ ea eb
    constructor
    · intro ab
      have ba := particle_section_rows w kc cb.1.1 eb (am_rev ab)
      obtain ⟨u,_,_,eu,_,_,_,_,n,p,⟨v,uv,nv⟩,tn,rp⟩ := (equation _ _ _ ca).mp ga
      have ua := particle_section_single w kc two three ca.1.1 eu ea
      have size : ∃ n h, NormAt Q e o a n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e :=
        ⟨n,p,⟨v,am_star_move w uv ua am_refl,am_move w nv ua am_refl am_refl⟩,tn,rp⟩
      obtain ⟨_,_,_,_,_,_,unique⟩ := (image a).mp size
      have left := (unique _ _ _ ca ga ea).1
      have right := (unique _ _ _ cb gb ba).1
      exact fun x y => (left x y).symm.trans (right x y)
    intro eq
    exact particle_section_single w kc two three cb.1.1 ((eq e a).mp ea) eb
  constructor
  · intro C' good
    obtain ⟨A',B',cc,gc⟩ := good
    have hC : exactGraph C' := ⟨A',B',cc,gc⟩
    constructor
    · rintro ⟨u,k,q,eu,ek,uq,kq⟩
      rcases (rows u k eu (particle_section_aligned w kc cc.1.1 ek)).mp ⟨q,uq,kq⟩ with ik|ck|hk
      · exact .inl ((graphs _ _ _ _ hH hC ei ek).mp ik)
      · exact .inr (.inl ((graphs _ _ _ _ hI hC ec ek).mp ck))
      exact .inr (.inr ((graphs _ _ _ _ hJ hC eh ek).mp hk))
    intro same
    obtain ⟨k,ek⟩ := (particle_span w kc two three cc.1.1 e).1
    have alternatives : SameRow Q i k ∨ SameRow Q c k ∨ SameRow Q h k := by
      rcases same with a|a|a
      · exact .inl ((graphs _ _ _ _ hH hC ei ek).mpr a)
      · exact .inr (.inl ((graphs _ _ _ _ hI hC ec ek).mpr a))
      exact .inr (.inr ((graphs _ _ _ _ hJ hC eh ek).mpr a))
    obtain ⟨q,iq,kq⟩ := (rows i k ei (particle_section_aligned w kc cc.1.1 ek)).mpr alternatives
    exact ⟨i,k,q,ei,ek,iq,kq⟩
  constructor
  · rintro ⟨u,k,q,eu,uk,uq,kq⟩
    rcases (rows u k eu (am_star_axis w (am_star_rev w uk))).mp ⟨q,uq,kq⟩ with ik|ck|hk
    · exact .inl ⟨u,i,eu,ei,am_star_move w uk am_refl (am_rev ik)⟩
    · exact .inr (.inl ⟨u,c,eu,ec,am_star_move w uk am_refl (am_rev ck)⟩)
    exact .inr (.inr ⟨u,h,eu,eh,am_star_move w uk am_refl (am_rev hk)⟩)
  intro reflected
  have close : ∀ A' a, PowerSpace Q e o K r A' → A' e a →
      (SameRow Q i a ∨ SameRow Q c a ∨ SameRow Q h a) → mirror H' A' → closes H' := by
    rintro A' a pa ea alternatives ⟨u,b,eu,eb,ub⟩
    have ua := am_star_move w ub am_refl (particle_section_single w kc two three pa.1 eb ea)
    obtain ⟨q,uq,aq⟩ := (rows u a eu (am_star_axis w (am_star_rev w ua))).mpr alternatives
    exact ⟨u,a,q,eu,ua,uq,aq⟩
  rcases reflected with a|a|a
  · exact close H' i ph ei (.inl am_refl) a
  · exact close I' c pi ec (.inr (.inl am_refl)) a
  exact close J' h pj eh (.inr (.inr am_refl)) a

#print axioms particle_shared_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
