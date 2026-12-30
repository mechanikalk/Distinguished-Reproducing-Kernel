import ParticleSectorCensus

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

/-- A normalized mode occurs exactly at a label whose successor
    is the paired thermal count of a minimal family. -/
theorem particle_sector_modes (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U) :
    ∀ l, (∃ I J N W, SameRow Q I e ∧ ExchangeMode Q e o K U t U k k t l I J N W) ↔
      ∃ 𝒮 a b, SharedAtom Q e o K L 𝒮 ∧ SectorCensus Q e o 𝒮 a b ∧ IntrinsicSum Q l e b := by
  intro l
  have spectrum := (particle_exchange_spectrum (l:=l) w kc lp two three four third twice neg rt).2
  constructor
  · intro mode
    obtain ⟨j,order,label⟩ := spectrum.mp mode
    have atom : SharedAtom Q e o K L (PowerSpace Q e o K j) :=
      (particle_atoms w kc lp two three four).mpr ⟨j,order,fun _ => Iff.rfl⟩
    have cj := ((particle_order_range w kc two three four).mp order).1
    obtain ⟨m,c,z,jm,census,zc,other,_⟩ := particle_census w cj
    have lz := (particle_label_rows w cj cj label other).mpr am_refl
    obtain ⟨F',sec,⟨x,v,hit,nv⟩,power⟩ := order
    exact ⟨_,m,c,atom,⟨F',x,v,j,⟨sec,power⟩,hit,nv,power,census⟩,
      (ag_rows w lz am_refl am_refl).mpr zc⟩
  rintro ⟨𝒮,a,b,atom,⟨F',x,v,j,mem,hit,nv,power,census⟩,lb⟩
  have order : SectionOrder Q e o K j := ⟨F',atom.1.1 _ mem,⟨x,v,hit,nv⟩,power⟩
  have cj := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨_,_,_,_,_,zc,⟨m,n,jm,mn,jn⟩,_,unique,_⟩ := particle_census w cj
  have lz := rc_injective w lb zc ((unique a b).mp census).2
  exact spectrum.mpr ⟨j,order,m,n,jm,mn,am_move w jn am_refl am_refl (am_rev lz)⟩

/-- Two minimal families agree exactly when their measured
    counts agree. The comparison allows different live probes. -/
theorem particle_sector_distinct (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U) :
    ∀ 𝒮 𝒯 a b c d, SharedAtom Q e o K L 𝒮 → SharedAtom Q e o K L 𝒯 →
      SectorCensus Q e o 𝒮 a b → SectorCensus Q e o 𝒯 c d →
      ((∀ F', 𝒮 F' ↔ 𝒯 F') ↔ SameRow Q a c) ∧ (SameRow Q a c ↔ SameRow Q b d) := by
  intro 𝒮 𝒯 a b c d left right first second
  obtain ⟨j,m,p',l,_,_,_,_,oj,sj,jm,_,lp',jl,_,_,atS,_⟩ :=
    particle_sector_census w kc lp two three four third twice neg rt left
  obtain ⟨n,q,v,z,_,_,_,_,on',sn,nq,_,zv,nz,_,_,atT,_⟩ :=
    particle_sector_census w kc lp two three four third twice neg rt right
  obtain ⟨am,bp⟩ := (atS a b).mp first
  obtain ⟨cq,dv⟩ := (atT c d).mp second
  have cj := ((particle_order_range w kc two three four).mp oj).1
  have cn := ((particle_order_range w kc two three four).mp on').1
  have lab := particle_label_rows w cj cn jl nz
  have back : SameRow Q a c → SameRow Q j n :=
    fun ac => rc_injective w jm nq (am_trans (am_rev am) (am_trans ac cq))
  have send : SameRow Q j n → SameRow Q a c := fun jn =>
    am_trans am (am_trans ((an_group w).single ((ag_rows w jn am_refl am_refl).mp jm) nq) (am_rev cq))
  have eq := particle_sector_equal (n:=n) w kc two three oj
  refine ⟨⟨fun same => send (eq.mp (fun F' => (sj F').symm.trans ((same F').trans (sn F')))),
    fun ac F' => (sj F').trans ((eq.mpr (back ac) F').trans (sn F').symm)⟩,?_,?_⟩
  · intro ac
    have lz := lab.mpr (back ac)
    exact am_trans bp (am_trans ((an_group w).single ((ag_rows w lz am_refl am_refl).mp lp') zv) (am_rev dv))
  intro bd
  exact send (lab.mp (rc_injective w lp' zv (am_trans (am_rev bp) (am_trans bd dv))))

/-- The second reading alone detects equality of minimal families
    when both profiles have the unit first reading. -/
theorem particle_sector_profiles (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U) :
    ∀ 𝒮 𝒯 a b c d l z I J N W A B C D, SharedAtom Q e o K L 𝒮 → SharedAtom Q e o K L 𝒯 →
      SectorCensus Q e o 𝒮 a b → SectorCensus Q e o 𝒯 c d →
      IntrinsicSum Q l e b → IntrinsicSum Q z e d → SameRow Q I e → SameRow Q A e →
      ExchangeMode Q e o K U t U k k t l I J N W → ExchangeMode Q e o K U t U k k t z A B C D →
      ((∀ F', 𝒮 F' ↔ 𝒯 F') ↔ SameRow Q J B) ∧ (SameRow Q J B → SameRow Q N C ∧ SameRow Q W D) := by
  intro 𝒮 𝒯 a b c d l z I J N W A B C D left right first second lb zd unit unit' m n
  obtain ⟨eq,counts⟩ := particle_sector_distinct w kc lp two three four third twice neg rt 𝒮 𝒯 a b c d left right first second
  obtain ⟨second',others⟩ := particle_exchange_separate w kc lp two three four third twice neg rt unit unit' m n
  have labels : SameRow Q b d ↔ SameRow Q l z :=
    ⟨rc_injective w lb zd,fun lz => (an_group w).single ((ag_rows w lz am_refl am_refl).mp lb) zd⟩
  exact ⟨eq.trans (counts.trans (labels.trans second')),fun same => others (second'.mpr same)⟩

#print axioms particle_sector_modes
#print axioms particle_sector_distinct
#print axioms particle_sector_profiles
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
