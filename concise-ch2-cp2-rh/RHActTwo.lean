import RHActCell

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


/-- A total map which preserves (5) and takes two different
    input rows to zero vanishes everywhere. Translate one input
    to zero. The resulting scalar kills a nonzero difference. -/
theorem act_two_zeros (w : rw_marked Q e o f M D P)
    (total : ∀ x, ∃ y, A x y)
    (pass : ∀ {k p q u v}, ¬ Origin Q k → A p u → A q v → Same Q k p q → Same Q k u v)
    (ij : ¬ Contact.Row Q i j) (io : A i o) (jo : A j o)
    (xz : A x z) : SameRow Q z o := by
  have g := an_group w
  have add := g.reversible.toProbeSum
  let H := fun p z => ∃ a, IntrinsicSum Q i p a ∧ A a z
  have all (p : X) : ∃ z, H p z := by
    obtain ⟨a,ip⟩ := add.total i p
    obtain ⟨z,h⟩ := total a
    exact ⟨z,a,ip,h⟩
  have keep : ∀ {k p q u v}, ¬ Origin Q k → H p u → H q v → Same Q k p q → Same Q k u v := by
    rintro k p q u v live ⟨a,ip,h⟩ ⟨b,iq,t⟩ pq
    exact pass live h t (add.compatible live (fun _ _ => Iff.rfl) pq ip iq)
  have oo : H o o := ⟨i,(add.zero g.origin i).2,io⟩
  obtain ⟨a,ea⟩ := all e
  have mul {p r : X} (h : H p r) := (ad_iff w g).mpr ⟨H,all,keep,oo,ea,h⟩
  obtain ⟨d,id'⟩ := g.reversible.onto i j
  have live : ¬ SameRow Q d o := fun row =>
    ij (am_rev (g.single ((ag_rows w am_refl row am_refl).mp id') (add.zero g.origin i).2))
  have ao := ((am_zero w (mul (p:=d) (r:=o) ⟨j,id',jo⟩)).mp am_refl).resolve_right live
  obtain ⟨p,ip⟩ := g.reversible.onto i x
  exact (am_zero w (mul (p:=p) (r:=z) ⟨x,ip,xz⟩)).mpr (.inl ao)

/-- Two shared values determine the entire response on rows.
    No blank or linearity law for either candidate is required. -/
theorem act_two_values (w : rw_marked Q e o f M D P)
    (left : (∀ p, ∃ z, A p z) ∧
      ∀ {k p q u v}, ¬ Origin Q k → A p u → A q v →
        Contact.Agree Q k p q → Contact.Agree Q k u v)
    (right : (∀ p, ∃ z, B p z) ∧
      ∀ {k p q u v}, ¬ Origin Q k → B p u → B q v →
        Contact.Agree Q k p q → Contact.Agree Q k u v)
    (ij : ¬ Contact.Row Q i j) (ia : A i a) (ib : B i a) (ja : A j b) (jb : B j b)
    (xu : A x u) (xv : B x v) : Contact.Row Q u v := by
  have g := an_group w
  let H := fun x z => ∃ p q, A x p ∧ B x q ∧ IntrinsicSum Q p z q
  have total (x : X) : ∃ z, H x z := by
    obtain ⟨p,xp⟩ := left.1 x
    obtain ⟨q,xq⟩ := right.1 x
    obtain ⟨z,sum⟩ := g.reversible.onto p q
    exact ⟨z,p,q,xp,xq,sum⟩
  have pass : ∀ {k p q u v}, ¬ Origin Q k → H p u → H q v → Same Q k p q → Same Q k u v := by
    rintro k p q u v live ⟨r,s,pr,ps,ru⟩ ⟨a,b,qa,qb,av⟩ pq
    have h := (frame_directional w.1).mpr pq
    exact ad_back g live ru av ((frame_directional w.1).mp (left.2 live pr qa h))
      ((frame_directional w.1).mp (right.2 live ps qb h))
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨d,ud⟩ := g.reversible.onto u v
  have dz := act_two_zeros (A:=H) (x:=x) (z:=d) w total pass ij
    ⟨a,a,ia,ib,(zero a).2⟩ ⟨b,b,ja,jb,(zero b).2⟩ ⟨u,v,xu,xv,ud⟩
  exact g.single (zero u).2 ((ag_rows w am_refl dz am_refl).mp ud)

#print axioms act_two_zeros
#print axioms act_two_values
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
