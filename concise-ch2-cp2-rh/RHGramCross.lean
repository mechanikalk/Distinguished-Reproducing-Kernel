import RHPencilLaws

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

variable {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Signed Hermitian four-point reading. Diagonals may vanish and the
    numerator may vanish. Only the two denominator entries must be live. -/
def GramCross (Q : X → X → Prop) (e o : X) (sign : Bool) (A B C D : X × X) (r : X) : Prop :=
  ∃ a b c d, hs_form Q e o sign A C a ∧ hs_form Q e o sign B D b ∧
    hs_form Q e o sign A D c ∧ hs_form Q e o sign B C d ∧ CrossFraction Q e o a b c d r

theorem gram_at (w : rw_marked Q e o f M D P)
    (ac : hs_form Q e o sign A₁ A₃ a) (bd : hs_form Q e o sign A₂ A₄ b)
    (ad : hs_form Q e o sign A₁ A₄ c) (bc : hs_form Q e o sign A₂ A₃ d) :
    GramCross Q e o sign A₁ A₂ A₃ A₄ r ↔ CrossFraction Q e o a b c d r := by
  constructor
  · rintro ⟨_,_,_,_,i,j,k,l,h⟩
    exact fraction_change w (hs_unique w i ac) (hs_unique w j bd) (hs_unique w k ad) (hs_unique w l bc) h
  exact fun h => ⟨a,b,c,d,ac,bd,ad,bc,h⟩

theorem gram_domain (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e A₁.1) (rb : Aligned Q e A₂.1)
    (rc : Aligned Q e A₃.1) (rd : Aligned Q e A₄.1) :
    (∃ r, GramCross Q e o sign A₁ A₂ A₃ A₄ r) ↔
      ¬ hs_form Q e o sign A₁ A₄ o ∧ ¬ hs_form Q e o sign A₂ A₃ o := by
  obtain ⟨a,ac⟩ := hs_total w sign ra rc A₁.2 A₃.2
  obtain ⟨b,bd⟩ := hs_total w sign rb rd A₂.2 A₄.2
  obtain ⟨c,ad⟩ := hs_total w sign ra rd A₁.2 A₄.2
  obtain ⟨d,bc⟩ := hs_total w sign rb rc A₂.2 A₃.2
  have test := fraction_domain w (hs_axis w ac) (hs_axis w bd) (hs_axis w ad) (hs_axis w bc)
  have eq := fun r => gram_at (r:=r) (A₁:=A₁) (A₂:=A₂) (A₃:=A₃) (A₄:=A₄) w ac bd ad bc
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨nc,nd⟩ := test.mp ⟨r,(eq r).mp h⟩
    exact ⟨fun z => nc ((hs_zero w ad).mpr z),fun z => nd ((hs_zero w bc).mpr z)⟩
  rintro ⟨nc,nd⟩
  obtain ⟨r,h⟩ := test.mpr ⟨fun z => nc ((hs_zero w ad).mp z),fun z => nd ((hs_zero w bc).mp z)⟩
  exact ⟨r,(eq r).mpr h⟩

theorem gram_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (one : GramCross Q e o sign A₁ A₂ A₃ A₄ r)
    (two : GramCross Q e o sign A₁ A₂ A₃ A₄ s) : r = s := by
  obtain ⟨_,_,_,_,ac,bd,ad,bc,_,_,ab,cd,nj,rj⟩ := one
  have sj := ((fraction_at w ab cd).mp ((gram_at w ac bd ad bc).mp two)).2
  have rj' := aq_comm w rj (am_closed w cd (hs_axis w bc))
  have sj' := aq_comm w sj (am_closed w cd (hs_axis w bc))
  exact pin (rw_exact pin (ad_axis w sj)) ((am_cancel w nj rj' sj').mpr am_refl)

/-- The two-point invariant is a repeated four-point reading, with
    exactly the same domain. No nonorthogonality restriction is used. -/
theorem gram_read (w : rw_marked Q e o f M D P) :
    hs_read Q e o sign A₁.1 A₁.2 A₂.1 A₂.2 q t ↔
      GramCross Q e o sign A₁ A₂ A₂ A₁ t ∧ IntrinsicSum Q q t e := by
  constructor
  · rintro ⟨i,j,c,d,r,s,xx,yy,xy,yx,ij,cd,nr,div,sum⟩
    exact ⟨⟨c,d,i,j,xy,yx,xx,yy,s,r,cd,ij,nr,
      (hs_div_exact w (am_closed w ij (hs_axis w yy)) nr).mp div⟩,sum⟩
  rintro ⟨⟨c,d,i,j,xy,yx,xx,yy,s,r,cd,ij,nr,tr⟩,sum⟩
  exact ⟨i,j,c,d,r,s,xx,yy,xy,yx,ij,cd,nr,
    (hs_div_exact w (am_closed w ij (hs_axis w yy)) nr).mpr tr,sum⟩

theorem gram_unit (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (read : hs_read Q e o true A₁.1 A₁.2 A₂.1 A₂.2 q t) :
    GramCross Q e o true A₁ A₂ A₂ A₁ e ↔ q = o := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  constructor
  · intro h
    have other := (gram_read (A₁:=A₁) (A₂:=A₂) (sign:=true) w).mpr ⟨h,(zero e).1⟩
    exact pin (rw_exact pin (am_null w)) (hs_read_unique w read other).1
  intro h
  cases h
  obtain ⟨frac,sum⟩ := (gram_read (A₁:=A₁) (A₂:=A₂) w).mp read
  have te : t = e := pin (rw_exact pin am_unit) ((an_group w).single (zero t).1 sum)
  cases te
  exact frac

#print axioms GramCross
#print axioms gram_at
#print axioms gram_domain
#print axioms gram_unique
#print axioms gram_read
#print axioms gram_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
