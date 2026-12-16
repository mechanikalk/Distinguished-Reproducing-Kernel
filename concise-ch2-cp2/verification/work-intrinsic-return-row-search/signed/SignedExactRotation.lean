import SignedExactProbes

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin)

local notation "TurnPt" => Option Bool

/-- The blank and the reference can exchange places in the triple
    relation. The axial probes and all six placements pass. Yet the
    neighbor without a loop cannot turn onto the reference line. -/
theorem hs_exact_rotation_gap :
    ∃ (Q : TurnPt → TurnPt → Prop) (e o z : TurnPt),
      (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧
      (∀ x, Aligned Q e x →
        (∃ t, Aligned Q e t ∧ ∀ y, Aligned Q e y → (Q y t ↔ y=x)) ∨
        (∃ t, ∀ y, Aligned Q e y → (Aligned Q t y ↔ y=x))) ∧
      hs_rectangle Q e ∧ (∃ G, hs_col_action Q G ∧ G o e) ∧
      e ≠ o ∧ Q e e ∧ Q z e ∧ ¬ Q z z ∧
      (¬ ∃ a V, Bridge Q Q V ∧ V z a ∧ Aligned Q e a) ∧
      ¬ Concise.ContactInput.datum Q := by
  let o : TurnPt := none
  let e : TurnPt := some true
  let z : TurnPt := some false
  let bit (x y : TurnPt) : Bool :=
    Option.casesOn (motive := fun _ => Bool) x false fun p =>
      Option.casesOn (motive := fun _ => Bool) y false fun q => p || q
  let Q (x y : TurnPt) := bit x y = true
  have zero : Origin Q o := fun _ h => Bool.noConfusion h
  have sym : ∀ x y, Q x y → Q y x := by
    rintro (_|p) (_|q)
    · exact fun h => h
    · exact fun h => h
    · exact fun h => h
    cases p <;> cases q <;> exact fun h => h
  have ee : Q e e := rfl
  have ze : Q z e := rfl
  have zz : ¬ Q z z := fun h => Bool.noConfusion h
  have ne : ¬ Origin Q e := fun h => h e ee
  have eo : e ≠ o := fun eq => ne (eq.symm ▸ zero)
  have off : ¬ Aligned Q e z := fun h => zz ((ge_touch (t := e) h ee ze z).mp (sym z e ze))
  have names : ∀ x : TurnPt, x=o ∨ x=e ∨ x=z := by
    rintro (_|p)
    · exact .inl rfl
    cases p
    · exact .inr (.inr rfl)
    exact .inr (.inl rfl)
  have line {x y : TurnPt} (xy : Aligned Q x y) : x=o ∨ y=o ∨ x=y := by
    rcases names x with xo|xe|xz
    · exact .inl xo
    · rcases names y with yo|ye|yz
      · exact .inr (.inl yo)
      · exact .inr (.inr (xe.trans ye.symm))
      exact (off (xe ▸ yz ▸ xy)).elim
    rcases names y with yo|ye|yz
    · exact .inr (.inl yo)
    · exact (off (ye ▸ xz ▸ total_aligned_flip xy)).elim
    exact .inr (.inr (xz.trans yz.symm))
  have axis {x : TurnPt} (ex : Aligned Q e x) : x=o ∨ x=e :=
    ((line ex).resolve_left eo).imp id Eq.symm
  have missing : ¬ ∃ a V, Bridge Q Q V ∧ V z a ∧ Aligned Q e a := by
    rintro ⟨a,V,d,za,ea⟩
    rcases axis ea with ao|ae
    · have blank : Origin Q a := ao.symm ▸ zero
      exact (d.origin za).mpr blank e ze
    subst a
    exact zz ((d.edge za za).mpr ee)
  have pair (x y : TurnPt) : Aligned Q x y ∨ Q x e ∧ Q y e := by
    have status (a : TurnPt) : Origin Q a ∨ Q a e := by
      rcases names a with ao|ae|az
      · exact .inl (ao.symm ▸ zero)
      · exact .inr (ae.symm ▸ ee)
      exact .inr (az.symm ▸ ze)
    rcases status x with empty|xe
    · exact .inl (hs_col_blank empty y)
    rcases status y with empty|ye
    · exact .inl (total_aligned_flip (hs_col_blank empty x))
    exact .inr ⟨xe,ye⟩
  have col (x y a : TurnPt) : hs_col Q x y a ↔ (x=y ∨ x=a ∨ y=a) := by
    apply hs_col_read.trans
    constructor
    · rintro (⟨xy,xa,ya⟩|⟨k,xk,yk,ak⟩)
      · rcases line xy with xo|yo|same
        · rcases line ya with yo|ao|same
          · exact .inl (xo.trans yo.symm)
          · exact .inr (.inl (xo.trans ao.symm))
          exact .inr (.inr same)
        · rcases line xa with xo|ao|same
          · exact .inl (xo.trans yo.symm)
          · exact .inr (.inr (yo.trans ao.symm))
          exact .inr (.inl same)
        exact .inl same
      have live {b : TurnPt} (bk : Q b k) : b=e ∨ b=z :=
        (names b).resolve_left (fun bo => zero k (bo ▸ bk))
      rcases live xk with hx|hx <;> rcases live yk with hy|hy <;>
        rcases live ak with ha|ha <;>
          first
          | exact .inl (hx.trans hy.symm)
          | exact .inr (.inl (hx.trans ha.symm))
          | exact .inr (.inr (hy.trans ha.symm))
    rintro (xy|xa|ya)
    · subst y
      rcases pair x a with h|⟨u,v⟩
      · exact .inl ⟨am_unit,h,h⟩
      exact .inr ⟨e,u,u,v⟩
    · subst a
      rcases pair x y with h|⟨u,v⟩
      · exact .inl ⟨h,am_unit,total_aligned_flip h⟩
      exact .inr ⟨e,u,v,u⟩
    subst a
    rcases pair x y with h|⟨u,v⟩
    · exact .inl ⟨h,h,am_unit⟩
    exact .inr ⟨e,u,v,v⟩
  let flip3 (x : TurnPt) : TurnPt :=
    Option.casesOn (motive := fun _ => TurnPt) x e fun p =>
      Bool.casesOn (motive := fun _ => TurnPt) p z o
  have undo : ∀ x, flip3 (flip3 x) = x := by
    rintro (_|p)
    · rfl
    cases p <;> rfl
  have eq (x y : TurnPt) : x=y ↔ flip3 x=flip3 y :=
    ⟨congrArg flip3,fun h => (undo x).symm.trans ((congrArg flip3 h).trans (undo y))⟩
  have action : hs_col_action Q (fun x y => flip3 x = y) := by
    refine ⟨fun x => ⟨_,rfl⟩,fun x => ⟨flip3 x,undo x⟩,?_⟩
    rintro x y a _ _ _ rfl rfl rfl
    exact (col x y a).trans ((or_congr (eq x y) (or_congr (eq x a) (eq y a))).trans
      (col _ _ _).symm)
  refine ⟨Q,e,o,z,sym,zero,?_,?_,⟨_,action,rfl⟩,eo,ee,ze,zz,missing,?_⟩
  · intro x ex
    rcases axis ex with xo|xe
    · subst x
      refine .inr ⟨z,?_⟩
      intro y ey
      refine ⟨fun zy => ?_,fun yo => yo.symm ▸ total_aligned_flip (hs_col_blank zero z)⟩
      exact (axis ey).resolve_right (fun ye => off (ye ▸ total_aligned_flip zy))
    subst x
    refine .inl ⟨e,am_unit,?_⟩
    intro y ey
    exact ⟨fun ye => (axis ey).resolve_left (fun yo => zero e (yo ▸ ye)),
      fun h => h.symm ▸ ee⟩
  · intro a b ea eb
    rcases axis ea with ao|ae
    · exact .inl (ao.symm ▸ zero)
    rcases axis eb with bo|be
    · exact .inr (.inl (bo.symm ▸ zero))
    subst a
    subst b
    have step : ∃ H J, pmv_pair Q H J ∧ H e e ∧ J e e := ⟨Eq,Eq,hs_exact_id Q,rfl,rfl⟩
    exact .inr (.inr ⟨e,e,e,e,e,step,step,step,step,step,step⟩)
  intro h
  obtain ⟨i,a,M,j,D,frame⟩ := ls_input.mpr h
  obtain ⟨_,_,w⟩ := rw_fixed.mp frame
  exact missing (hs_ray_turn w ne z)

#print axioms hs_exact_rotation_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
