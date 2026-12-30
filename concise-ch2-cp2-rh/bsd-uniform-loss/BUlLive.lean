import BQtReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}


/-- If two successive entries on the original retained column were
    blank, the preceding entry would also be blank, back to the unit. -/
theorem bul_double (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pa : rpow_at Q e o p k a) (ab : am_mul Q e o p a b)
    (ax : BUCoeff Q e o A B h a x) (by' : BUCoeff Q e o A B h b y)
    (xo : SameRow Q x o) : ¬ SameRow Q y o := by
  have law := bu_law w hA hB ((bu_mask w hA hB).2 h mask).1
  have data := bu_data w law
  obtain ⟨v,pv⟩ := data.1 p hp.1 hp.2.1
  refine rpow_induct pa (fun _ a => ∀ b x y, am_mul Q e o p a b →
    BUCoeff Q e o A B h a x → BUCoeff Q e o A B h b y →
    SameRow Q x o → ¬ SameRow Q y o) ?_ ?_ b x y ab ax by' xo
  · intro _ a _ ae _ x _ _ hit _ zero _
    have ex := data.2.2 e a e x (count_one w) (am_one_live w) (am_rev ae)
      (bu_start am_refl am_refl) hit
    exact am_one_live w (am_trans ex zero)
  intro _ _ d m prev prior _ pd n u z pm mu nz uo zo
  have hd := bmo_count w hp.1 prev
  obtain ⟨r,dr⟩ := data.1 d hd (bmo_live w hp.2.1 prev)
  obtain ⟨_,_,pr,vu,rel⟩ := be_column_pair w law hp keep pv hd pd pm dr mu nz
  have prod := am_trans ((rc_add_zero w zo).mp (an_swap w rel)) ((am_zero w vu).mpr (.inr uo))
  exact prior m r u pd dr mu (((am_zero w pr).mp prod).resolve_left hp.2.1) uo

/-- At positive depth the same three entries read the omitted column
    at the highest exponent. Its strictly positive value rules out
    three successive blanks. -/
theorem bul_triple (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ni : ¬ SameRow Q i o)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pa : rpow_at Q e o p k a) (ab : am_mul Q e o p a b) (bc : am_mul Q e o p b c)
    (ax : G a x) (by' : G b y) (cz : G c z)
    (xo : SameRow Q x o) (yo : SameRow Q y o) : ¬ SameRow Q z o := by
  obtain ⟨_,⟨r,two,hr,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src path).2
  obtain ⟨v,pv⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨_,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨_,hl,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨d,rd,hd⟩ := bmo_pow w hr.1 (rpow_count pa)
  obtain ⟨_,_,rm⟩ := cd_mul w hr.1 hd
  obtain ⟨t,ht,lt⟩ := cd_mul w hl hd
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨_,js⟩ := (an_group w).reversible.toProbeSum.total j e
  have rt := rpow_succ (rpow_succ rd kj rm) js (bhc_assoc w rr rm lt)
  obtain ⟨s,ts⟩ := data.1 t ht (bmo_live w hr.2.1 rt)
  have ns := (bpo_positive w hA hB mask two hr path ni rt ts).2
  obtain ⟨_,_,_,px,vy,left,right⟩ := bpy_full w hA hB mask hp keep pv hr cut pp rr
    path pa rd (am_compose w pp ab bc) lt ab ax by' cz ts
  have zu := (rc_add_zero w ((am_zero w px).mpr (.inr xo))).mp left
  have su := (rc_add_zero w ((am_zero w vy).mpr (.inr yo))).mp right
  exact fun zo => ns (am_trans su (am_trans (am_rev zu) zo))

#print axioms bul_double
#print axioms bul_triple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
