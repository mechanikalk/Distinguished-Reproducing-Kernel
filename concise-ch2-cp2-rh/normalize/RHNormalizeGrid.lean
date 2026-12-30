import RHNormalizeSign

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

open Nine

/-- Every perpendicular comparison has an output on the nine
    points. Compute the inverse quarter-turn over the three values. -/
theorem normalize_quarter (x : Nine.Pt) :
    PathTurn (Links (table true)) J I x (turn (turn (turn x))) := by
  let y := turn (turn (turn x))
  have zero : dot y x = .z := by
    have h := perpendicular y
    have eq : turn y = x := (nine_turn true).2.2.1 x
    exact (congrArg (dot y) eq.symm).trans h
  constructor
  · intro t xt hit
    have val : dot y t = .z := by
      rcases (nine_directions true x t).mp xt with h|h|h|h
      · subst x
        exact dot_zero t
      · subst t
        exact dot_comm y O
      · subst t
        exact zero
      subst t
      exact (dot_scale y .m x).trans (congrArg neg zero)
    exact (show F.z ≠ target true from by decide) (val.symm.trans (nine_link.mp hit))
  intro p q pj qi miss
  have a : p.2 = .p := (dot_j p).symm.trans (nine_link.mp (nine_swap pj))
  have b : q.1 = .p := (dot_i q).symm.trans (nine_link.mp (nine_swap qi))
  have d : dot q p = .z := by
    have pos : dot q p ≠ .p := fun h => miss p (.inl (fun _ => Iff.rfl)) (nine_link.mpr h)
    have neg' : dot q p ≠ .m := fun h => miss _ (minus_along true p)
      (nine_link.mpr ((dot_scale _ _ _).trans (congrArg neg h)))
    cases h : dot q p
    · rfl
    · exact (pos h).elim
    exact (neg' h).elim
  apply normalize_match
  have pairValue (u v l r : F) (z : dot (.p,v) (u,.p) = .z) :
      dot (turn (turn (turn (l,r)))) (.p,v) = dot (u,.p) (l,r) := by
    have vu : v = neg u := (show dot (.p,v) (u,.p) = .z ↔ v = neg u from by
      cases u <;> cases v <;> decide).mp z
    subst v
    cases u <;> cases l <;> cases r <;> rfl
  rcases p with ⟨u,w⟩
  rcases q with ⟨r,v⟩
  change w = .p at a
  change r = .p at b
  subst w
  subst r
  exact pairValue u v x.1 x.2 d

/-- The displacement diagram computes addition of I. -/
theorem normalize_translate (x u : Nine.Pt) :
    LocalStep (Links (table true)) I J x u ↔ u=add I x := by
  have dI : Links (table true) D I := nine_link.mpr rfl
  have dJ : Links (table true) D J := nine_link.mpr rfl
  constructor
  · rintro ⟨d,di,dj,xu,a,b,c,r,ia,xa,jb,ab,ci,bc,ir,rc,ur⟩
    have left {w : Nine.Pt} (h : Links (table true) w I) : w.1 = .p :=
      (dot_i w).symm.trans (nine_link.mp (nine_swap h))
    have dd : d = D := Prod.ext (left di) ((dot_j d).symm.trans (nine_link.mp (nine_swap dj)))
    subst d
    have along {w : Nine.Pt} (h : Contact.A (Links (table true)) I w) : w.2 = .z := by
      rcases nine_along (by decide : I ≠ O) h with h|h|h
      · exact congrArg Prod.snd h
      · exact congrArg Prod.snd h.symm
      exact congrArg Prod.snd h
    have bj : b.1 = .z := by
      rcases nine_along (by decide : J ≠ O) jb with h|h|h
      · exact congrArg Prod.fst h
      · exact congrArg Prod.fst h.symm
      exact congrArg Prod.fst h
    have eq := nine_d.mp ab
    have d' := nine_d.mp rc
    rw [along ia,plus_zero,bj,zero_plus] at eq
    rw [along ir,plus_zero,left ci,← nine_j.mp bc,← eq,← nine_i.mp xa] at d'
    exact Prod.ext ((nine_i.mp ur).trans d') (nine_j.mp xu).symm
  rintro rfl
  have axisI (a : F) : Contact.A (Links (table true)) I (a,.z) := by
    cases a
    · exact .inr (fun ⟨t,_,h⟩ => nine_origin true t h)
    · exact .inl (fun _ => Iff.rfl)
    exact minus_along true I
  have axisJ (a : F) : Contact.A (Links (table true)) J (.z,a) := by
    cases a
    · exact .inr (fun ⟨t,_,h⟩ => nine_origin true t h)
    · exact .inl (fun _ => Iff.rfl)
    exact minus_along true J
  exact ⟨D,dI,dJ,nine_j.mpr rfl,(x.1,.z),(.z,x.1),(.p,x.1),(plus .p x.1,.z),
    axisI _,nine_i.mpr rfl,axisJ _,nine_d.mpr (plus_zero _),
    nine_swap (nine_link.mpr (dot_i _)),nine_j.mpr rfl,axisI _,
    nine_d.mpr (plus_zero _),nine_i.mpr rfl⟩

#print axioms normalize_quarter
#print axioms normalize_translate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
