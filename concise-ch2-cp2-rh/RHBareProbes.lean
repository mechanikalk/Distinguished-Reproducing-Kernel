import RHBareMinor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- The recovered coordinate area is one instance of the contact
    comparison. This also supplies a pair with nonzero response. -/
theorem bare_basic (w : rw_marked Q e o f M D P) (loop : Q e e)
    (uv : wa Q e f o u v a) :
    ContactMinor Q u v e f p z ↔ am_mul Q e o a p z := by
  obtain ⟨_,_,_,_,m,n,ue,uf,ve,vf,ad,bc,sum⟩ := uv
  exact bare_minor w loop ue uf ve vf ⟨m,n,ad,bc,an_swap w sum⟩

/-- The same multiplier n is used before and after every operation
    for the fixed probes k,l. This includes dependent probes. -/
theorem bare_probes (w : rw_marked Q e o f M D P) (loop : Q e e) (k l : X) :
    ∃ n, Aligned Q e n ∧ ∀ u v a r, wa Q e f o u v a → am_mul Q e o a n r →
      ∀ p z, ContactMinor Q u v k l p z ↔ am_mul Q e o r p z := by
  obtain ⟨g,ek,_⟩ := ap_total w e k
  obtain ⟨h,el,_⟩ := ap_total w e l
  obtain ⟨i,fk,_⟩ := ap_total w f k
  obtain ⟨j,fl,_⟩ := ap_total w f l
  obtain ⟨n,minor⟩ := hp_minor_total w ek.1 el.1 i j
  refine ⟨n,hp_minor_axis w fk.1 fl.1 minor,?_⟩
  intro u v a r uv an p z
  obtain ⟨b,c,d,t,m,q,ue,uf,ve,vf,bt,cd,sum⟩ := uv
  have det : hp_minor Q e o b c d t a := ⟨m,q,bt,cd,an_swap w sum⟩
  obtain ⟨_,uk,_⟩ := ap_total w u k
  obtain ⟨_,ul,_⟩ := ap_total w u l
  obtain ⟨_,vk,_⟩ := ap_total w v k
  obtain ⟨_,vl,_⟩ := ap_total w v l
  exact bare_minor w loop uk ul vk vl
    (hp_two w ek.1 el.1 fk.1 fl.1 (hp_transpose w ve.1 det) minor
      (bare_combine w ek fk ue uf uk) (bare_combine w el fl ue uf ul)
      (bare_combine w ek fk ve vf vk) (bare_combine w el fl ve vf vl) an)

#print axioms bare_basic
#print axioms bare_probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
