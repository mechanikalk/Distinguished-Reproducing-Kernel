import NativeCodeInfinite

/-! All incidences are confined to one block. Distinct blocks give
distinct rows even though no additional nonzero kernel label is used. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Many
open NativeIncidencePlane (Origin Radial)
open Pt
variable {x y : Pt} {n : Nat}

theorem edge : Q x y ↔ block x=block y ∧ Orbit.Q (tag x) (tag y) := by
  constructor
  · intro h
    by_cases same : block x=block y
    · exact ⟨same,(if_pos same : K x y=_).symm.trans h⟩
    · exact Orbit.Val.noConfusion ((if_neg same : K x y=_).symm.trans h)
  · rintro ⟨same,h⟩
    exact (if_pos same : K x y=_).trans h

theorem symmetric (x y : Pt) : Q x y ↔ Q y x :=
  edge.trans ((and_congr eq_comm (Orbit.symmetric _ _)).trans edge.symm)

theorem irreflexive (x : Pt) : ¬ Q x x := fun h => Orbit.irreflexive _ (edge.mp h).2

theorem isolated : Origin Q origin := fun _ h => Orbit.isolated _ (edge.mp h).2

theorem fork : Fork Q :=
  ⟨A 0 .p0,B 0 .p0,A 0 .p2,fun h => Pt.noConfusion h,rfl,rfl⟩

theorem no_box : ¬ Box Q := by
  rintro ⟨x,y,z,w,xy,zw,a,b,c,d⟩
  have s := (edge.mp a).1
  apply Orbit.no_box
  exact ⟨tag x,tag y,tag z,tag w,
    fun h => xy (point_eq (s.trans (edge.mp b).1.symm) h),
    fun h => zw (point_eq (s.symm.trans (edge.mp c).1) h),
    (edge.mp a).2,(edge.mp b).2,(edge.mp c).2,(edge.mp d).2⟩

theorem probe {v : Orbit.Pt} (h : block x=n) :
    Q x (put n v) ↔ Orbit.Q (tag x) v := by
  constructor
  · intro g
    exact tag_put n v ▸ (edge.mp g).2
  · intro g
    apply edge.mpr
    refine ⟨?_,by rw [tag_put]; exact g⟩
    cases v with
    | origin => exact False.elim (Orbit.isolated _ ((Orbit.symmetric _ _).mp g))
    | A _ | B _ => exact h

theorem origin_iff : Origin Q x ↔ x=origin := by
  refine ⟨fun h => ?_,fun eq => eq.symm ▸ isolated⟩
  have e : tag x=.origin := Orbit.origin_iff.mp (fun _ g => h _ ((probe rfl).mpr g))
  exact (put_tag x).symm.trans (congrArg (put (block x)) e)

theorem row_eq (h : SameRow Q x y) : x=y := by
  by_cases s : block x=block y
  · exact point_eq s (Orbit.row_eq (fun z =>
      (probe (v:=z) s).symm.trans ((h _).trans (probe rfl))))
  · have hx : Origin Q x := fun z p =>
      s ((edge.mp p).1.trans (edge.mp ((h z).mp p)).1.symm)
    have hy : Origin Q y := fun z p => hx z ((h z).mpr p)
    exact (origin_iff.mp hx).trans (origin_iff.mp hy).symm

theorem separation : RowSeparation Q := fun _ _ ne h => False.elim (ne (row_eq h))

theorem distinct_rows {n m : Nat} (h : SameRow Q (A n .p0) (A m .p0)) : n=m :=
  congrArg block (row_eq h)

theorem infinite_rows : ∃ f : Nat → Pt, ∀ n m, SameRow Q (f n) (f m) → n=m :=
  ⟨fun n => A n .p0,fun _ _ => distinct_rows⟩

theorem radial {v : Orbit.Pt} (h : Radial Orbit.Q (tag x) v) :
    Radial Q x (put (block x) v) := by
  rcases h with rfl|g
  · exact .inl (put_tag x).symm
  right
  rintro ⟨u,hx,hy⟩
  have k := (edge.mp hy).2
  rw [tag_put] at k
  exact g ⟨_,(edge.mp hx).2,k⟩

#print axioms edge
#print axioms symmetric
#print axioms irreflexive
#print axioms isolated
#print axioms fork
#print axioms no_box
#print axioms origin_iff
#print axioms row_eq
#print axioms separation
#print axioms distinct_rows
#print axioms infinite_rows
#print axioms radial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Many
