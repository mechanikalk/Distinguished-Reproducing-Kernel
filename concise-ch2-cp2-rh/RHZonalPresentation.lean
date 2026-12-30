import RHZonalSequence
import RHZonalLabel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q R M D P M' D' P' : X → X → Prop}
variable {e o f e' o' f' i : X} {K L : X → X → X → Prop}

/-- Two presentations of the same ordered pair of tables agree at every
    coefficient index, even when the contact relations differ. Separation
    of names on the first axis suffices for literal agreement of the marks. -/
theorem zonal_presentation (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (w' : rw_marked R e' o' f' M' D' P')
    (k'' : ∀ x y z, K x y z ↔ ac_compact R e' o' x y z)
    (l'' : ∀ x y z, L x y z ↔ ac_partner R e' o' x y z) :
    e' = e ∧ o' = o ∧
    (∀ j, rc_count Q e o j ↔ rc_count R e' o' j) ∧
    (∀ j l, ZLabel Q e o j l ↔ ZLabel R e' o' j l) ∧
    (∀ l j k a b, ZStep Q e o l j k a b ↔ ZStep R e' o' l j k a b) ∧
    (∀ l j a, ZCoeff Q e o l j a ↔ ZCoeff R e' o' l j a) := by
  obtain ⟨ee,oo,add,_,mul,_,rows,_⟩ := hs_comparison_unique w k' l' w' k'' l''
  have he := pin (.inl rfl) (am_rev ee)
  have ho := pin (rw_exact pin (am_null w)) (am_rev oo)
  subst e'
  subst o'
  have axis (a : X) : Aligned Q e a ↔ Aligned R e a :=
    ⟨fun h => ad_axis w' ((mul a e a).mp (am_one_right w h)),
      fun h => ad_axis w ((mul a e a).mpr (am_one_right w' h))⟩
  have count (j : X) : rc_count Q e o j ↔ rc_count R e o j :=
    ⟨fun h => rc_induct h (rc_count R e o) (fun a z => rc_null ((rows a o).mp z))
      (fun a b _ prev ab => rc_succ prev ((add a e b).mp ab)),
     fun h => rc_induct h (rc_count Q e o) (fun a z => rc_null ((rows a o).mpr z))
      (fun a b _ prev ab => rc_succ prev ((add a e b).mpr ab))⟩
  have step (l j k a b : X) : ZStep Q e o l j k a b ↔ ZStep R e o l j k a b := by
    constructor
    · rintro ⟨r,t,q,u,v,jk,kr,jr,lq,qa,prod,vb⟩
      exact ⟨r,t,q,u,v,(add j e k).mp jk,(add k e r).mp kr,(mul j r t).mp jr,
        (add l q t).mp lq,(mul q a u).mp qa,(mul k r v).mp prod,(mul v b u).mp vb⟩
    rintro ⟨r,t,q,u,v,jk,kr,jr,lq,qa,prod,vb⟩
    exact ⟨r,t,q,u,v,(add j e k).mpr jk,(add k e r).mpr kr,(mul j r t).mpr jr,
      (add l q t).mpr lq,(mul q a u).mpr qa,(mul k r v).mpr prod,(mul v b u).mpr vb⟩
  refine ⟨rfl,rfl,count,?_,step,?_⟩
  · intro j l
    constructor
    · rintro ⟨m,n,jm,mn,jn⟩
      exact ⟨m,n,(add j e m).mp jm,(add m e n).mp mn,(mul j n l).mp jn⟩
    rintro ⟨m,n,jm,mn,jn⟩
    exact ⟨m,n,(add j e m).mpr jm,(add m e n).mpr mn,(mul j n l).mpr jn⟩
  intro l j a
  constructor
  · intro path
    exact path (ZCoeff R e o l) zcoeff_first (fun m n x y hm ry prev next =>
      zcoeff_next ((count m).mp hm) ((axis y).mp ry) prev ((step l m n x y).mp next))
  intro path
  exact path (ZCoeff Q e o l) zcoeff_first (fun m n x y hm ry prev next =>
    zcoeff_next ((count m).mpr hm) ((axis y).mpr ry) prev ((step l m n x y).mpr next))

/-- A fresh solution presentation supplies its own frame. All four
    graphs are recovered with the original origin. -/
theorem zonal_return (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sol : rax_solution R i K L) :
    i = e ∧ Origin R o ∧
    (∀ j, rc_count Q e o j ↔ rc_count R i o j) ∧
    (∀ j l, ZLabel Q e o j l ↔ ZLabel R i o j l) ∧
    (∀ l j k a b, ZStep Q e o l j k a b ↔ ZStep R i o l j k a b) ∧
    (∀ l j a, ZCoeff Q e o l j a ↔ ZCoeff R i o l j a) := by
  obtain ⟨j,_,_,_,_,g,k'',l''⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨ie,jo,graphs⟩ := zonal_presentation w pin k' l' g k'' l''
  subst j
  exact ⟨ie,ra_origin g,graphs⟩

#print axioms zonal_presentation
#print axioms zonal_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
