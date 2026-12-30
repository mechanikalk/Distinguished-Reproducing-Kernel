import ParticleFactorExact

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

/-- One shared action preserving a product acts on its two normalized
    factors by reciprocal phases, possibly interchanging their roles. -/
theorem particle_factor_motion (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (basis : PlaneFrame Q e o e u i) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (total : ∀ x, ∃ c, H' x c) (prod : SectionProduct Q e o F' G' H')
    (ck : TableAction K R') (pres : SectionMove R' H' H') :
    (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
      MotionGain Q e o R' F' a ∧ MotionGain Q e o R' G' b) ∨
    (∃ a b, am_star Q e o a b ∧ am_mul Q e o a b e ∧
      (∀ x y i j, R' x y → F' x i → G' y j → am_mul Q e o a i j) ∧
      (∀ x y i j, R' x y → G' x i → F' y j → am_mul Q e o b i j)) := by
  obtain ⟨p,pu⟩ := ck.onto u
  obtain ⟨q,qv⟩ := ck.onto v
  obtain ⟨lin,_⟩ := hs_action_linear w kc lp (hs_action_reverse ck)
  have pp := lin (x:=u) (u:=p) (y:=u) (v:=p) pu pu basis.2.1
  have qq := lin (x:=v) (u:=q) (y:=v) (v:=q) qv qv vv
  let A' := fun x a => ap_value Q e o x p a
  let B' := fun x a => ap_value Q e o x q a
  have left : SectionMove R' A' F' := by
    intro x y xy z
    exact (particle_primitive_move w kc lp ck pu x y xy z).trans (first y z).symm
  have right : SectionMove R' B' G' := by
    intro x y xy z
    exact (particle_primitive_move w kc lp ck qv x y xy z).trans (second y z).symm
  have alt : SectionProduct Q e o A' B' H' := by
    intro x j k m aj bk hm
    obtain ⟨y,xy⟩ := ck.total x
    exact prod y j k m ((left xy j).mp aj) ((right xy k).mp bk) ((pres xy m).mp hm)
  have options := (particle_factor_exact w basis pp qq first second
    (A':=A') (B':=B') (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) total prod).mp alt
  rcases options with ⟨a,b,star,ab,fa,gb⟩|⟨a,b,star,ab,fb,ga⟩
  · exact .inl ⟨a,b,star,ab,
      fun x y j k xy fj fk => fa x j k fj ((left xy k).mpr fk),
      fun x y j k xy gj gk => gb x j k gj ((right xy k).mpr gk)⟩
  exact .inr ⟨a,b,star,ab,
    fun x y j k xy fj gk => fb x j k fj ((right xy k).mpr gk),
    fun x y j k xy gj fk => ga x j k gj ((left xy k).mpr fk)⟩

#print axioms particle_factor_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
