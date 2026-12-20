"""Offline proof and input controls for the two count comparisons."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import check_op as audit
from test_counts import LockedBoundary, read_kernel


class SupplierBoundary(unittest.TestCase):
    def test_changed_claims(self):
        source = (audit.HERE / "OPReturn.lean").read_text()
        audit.public_claims(source)
        for original, changed in (
                ("CountDvd Q e o g z ↔ SameRow Q k e", "CountDvd Q e o g z ↔ SameRow Q k d"),
                ("SameRow Q w' v ∧ SameRow Q b a ∧ SameRow Q r n", "SameRow Q w' v ∧ SameRow Q b a"),
                ("CountGCD Q e o z u v ∧ am_mul Q e o a v u", "CountGCD Q e o m u v ∧ am_mul Q e o a v u"),
                ("am_mul Q e o a m n ∧ Smaller Q e o m n", "am_mul Q e o a m n ∧ Within Q e o m n"),
                ("(¬ CountDvd Q e o q z) ∧ ∃ x, am_mul Q e o q g x", "∃ x, am_mul Q e o q g x"),
                ("(¬ CountDvd Q e o d n) ∧ IntrinsicSum Q n n s) ↔",
                 "(¬ CountDvd Q e o d n) ∧ IntrinsicSum Q n n s) →"),
                ("am_mul Q e o m j v → Within Q e o i v", "am_mul Q e o m j v → Within Q e o v i"),
                ("IntrinsicSum Q x t n ∧ IntrinsicSum Q y e g", "IntrinsicSum Q x t n ∧ IntrinsicSum Q y d g"),
                ("IntrinsicSum Q t t h → Within Q e o h m", "IntrinsicSum Q t t h → Within Q e o t m"),
                ("OPSeparate Q e o i x z m ∧", "OPSeparate Q e o i x z x ∧"),
                ("CongruentCount Q e o m x a ∧", "CongruentCount Q e o m x m ∧"),
                ("IntrinsicSum Q u g z → ¬ TurnRoot Q e o z", "IntrinsicSum Q u g z → TurnRoot Q e o z"),
                ("OPSupply Q e o n r z →", "OPSupply Q e o n r y →"),
                ("(¬ SameRow Q q r) → am_mul Q e o x y u", "am_mul Q e o x y u"),
                ("∃ p a, CountPrime Q e o p ∧ rpow_at Q e o p l a ∧ CountDvd Q e o a n) ∧",
                 "∃ p a, CountPrime Q e o p ∧ rpow_at Q e o p t a ∧ CountDvd Q e o a n) ∧"),
                ("Within Q e o h i → IntrinsicSum Q u g c", "Within Q e o i h → IntrinsicSum Q u g c"),
                ("IntrinsicSum Q u g c → IntrinsicSum Q c e s", "IntrinsicSum Q u g c → IntrinsicSum Q c d s"),
                ("Within Q e o x z → Within Q e o x j →", "Within Q e o x z →"),
                ("(¬ ∃ y, rc_count Q e o y ∧ am_mul Q e o y y r)", "(¬ ∃ y, rc_count Q e o y ∧ am_mul Q e o y y x)"),
                ("CountDvd Q e o r v ↔ ¬ CountDvd Q e o q u", "CountDvd Q e o q v ↔ ¬ CountDvd Q e o q u"),
                ("CountDvd Q e o q b ↔ CountDvd Q e o d j", "CountDvd Q e o q b ↔ CountDvd Q e o d k"),
                ("IntrinsicSum Q k e m → CountDvd Q e o x m", "IntrinsicSum Q k e m → CountDvd Q e o x k"),
                ("am_mul Q e o q v b ∧ ¬ CountDvd Q e o q v", "am_mul Q e o q v b ∧ CountDvd Q e o q v"),
                ("CountDvd Q e o q m ∧ Within Q e o l k", "CountDvd Q e o q m ∧ Within Q e o t k"),
                ("(¬ SameRow Q z q) ∧ ¬ SameRow Q z r", "(¬ SameRow Q z q) ∧ ¬ SameRow Q z p"),
                ("CountPrime Q e o z ∧ CountDvd Q e o z n", "CountPrime Q e o z ∧ CountDvd Q e o z s"),
                ("IntrinsicSum Q y x j ∧", "IntrinsicSum Q y y j ∧"),
                ("Within Q e o y z) ∧", "Within Q e o x z) ∧"),
                ("Within Q e o x b → am_mul Q e o x x i", "Within Q e o x a → am_mul Q e o x x i"),
                ("CountCoprime Q e o z s", "CountCoprime Q e o z e"),
                ("CountDvd Q e o q b → SameRow Q q p", "CountDvd Q e o q b → SameRow Q q q"),
                ("CountDvd Q e o t u ↔ CongruentCount Q e o t x e", "CountDvd Q e o t u ↔ CongruentCount Q e o t x d"),
                ("SameRow Q q t ∨ CongruentCount Q e o t q e", "SameRow Q q t ∨ CongruentCount Q e o t q d"),
                ("am_mul Q e o t t a ∧ CountDvd Q e o a n", "am_mul Q e o t e a ∧ CountDvd Q e o a n"),
                ("rpow_at Q e o p l a ∧ CountDvd Q e o a n", "rpow_at Q e o p t a ∧ CountDvd Q e o a n"),
                ("CountDvd Q e o g s ↔ CountDvd Q e o g k", "CountDvd Q e o g s ↔ CountDvd Q e o g y"),
                ("IntrinsicSum Q h k r ∧", "IntrinsicSum Q k k r ∧"),
                ("SameRow Q k d ∨ Within Q e o n k", "SameRow Q k e ∨ Within Q e o n k"),
                ("CongruentCount Q e o q g e ∨ CongruentCount Q e o q g l", "CongruentCount Q e o q g e"),
                ("CongruentCount Q e o q p l ∧ TurnRoot", "CongruentCount Q e o q p e ∧ TurnRoot"),
                ("CountDvd Q e o d k ∧ Within Q e o i k", "CountDvd Q e o d k ∧ Within Q e o g k"),
                ("CountCoprime Q e o b q ∧ ¬ CountDvd Q e o s b", "CountCoprime Q e o b q ∧ CountDvd Q e o s b"),
                ("Smaller Q e o y q ∧ am_mul Q e o y y c", "Smaller Q e o y d ∧ am_mul Q e o y y c"),
                ("CountGCD Q e o s b q) ∧", "CountGCD Q e o s b p) ∧"),
                ("am_mul Q e o u v m ∧ CountDvd Q e o b m", "am_mul Q e o u v m ∧ CountDvd Q e o b u"),
                ("Divides Q e o i h a ↔ CountDvd Q e o q k", "Divides Q e o i h a ↔ CountDvd Q e o p k"),
                ("am_mul Q e o t k j", "am_mul Q e o g k j"),
                ("¬ Within Q e o h j", "Within Q e o h j"),
                ("am_mul Q e o g g r", "am_mul Q e o g h r"),
                ("CountDvd Q e o n b ↔ Divides Q e o i r z", "CountDvd Q e o n b → Divides Q e o i r z"),
                ("am_mul Q e o g h z ∧ (¬ CountPrime", "am_mul Q e o g g z ∧ (¬ CountPrime"),
                ("Within Q e o p m ∧ ((¬", "Within Q e o m p ∧ ((¬"),
                ("CountCoprime Q e o b s", "CountCoprime Q e o b e"),
                ("CountDvd Q e o q b ↔ CountDvd Q e o l j", "CountDvd Q e o q b ↔ CountDvd Q e o d j"),
                ("CongruentCount Q e o q r p", "CongruentCount Q e o q r e"),
                ("CountDvd Q e o q b ↔ CountDvd Q e o q j", "CountDvd Q e o q b → CountDvd Q e o q j"),
                ("DivisorRead Q e o y i v ∧ CountDvd Q e o r v", "DivisorRead Q e o y i v ∧ CountDvd Q e o q v"),
                ("Smaller Q e o m p ∧ Within Q e o p x", "Smaller Q e o m p ∧ Within Q e o p b"),
                ("CountGCD Q e o b r p", "CountGCD Q e o b r q"),
                ("CountCoprime Q e o b q", "CountCoprime Q e o b e"),
                ("CountDvd Q e o r b ↔ SameRow Q q e", "CountDvd Q e o r b → SameRow Q q e"),
                ("CountDvd Q e o p b ↔ CountDvd Q e o p r", "CountDvd Q e o p b → CountDvd Q e o p r"),
                ("IntrinsicSum Q c e r ∧ CountDvd Q e o r b ∧", "IntrinsicSum Q c e r ∧ CountDvd Q e o p b ∧"),
                ("CountDvd Q e o d y ∧ Smaller Q e o y x", "CountDvd Q e o d y ∧ Within Q e o y x"),
                ("CountDvd Q e o d y → Smaller Q e o y x", "Smaller Q e o y x"),
                ("CountDvd Q e o r q ↔ CountDvd Q e o r b", "CountDvd Q e o r q → CountDvd Q e o r b"),
                ("DivisorRead Q e o b c s → ¬ IntrinsicSum", "DivisorRead Q e o b c s → IntrinsicSum"),
                ("CongruentCount Q e o l k e", "CongruentCount Q e o l p e"),
                ("TurnRoot Q e o p", "TurnRoot Q e o n"),
                ("¬ CountDvd Q e o d i) ↔ SameRow", "¬ CountDvd Q e o d i) → SameRow"),
                ("am_mul Q e o r v m", "am_mul Q e o r r m"),
                ("am_mul Q e o y y m", "am_mul Q e o y y n"),
                ("SameRow Q y x) ∧", "SameRow Q x x) ∧"),
                ("Smaller Q e o x p ∧ rc_count", "Within Q e o x p ∧ rc_count"),
                ("CountPrime Q e o b ↔ SameRow Q q e", "CountPrime Q e o b ↔ SameRow Q p e"),
                ("Within Q e o h j", "Within Q e o j h"),
                ("Within Q e o d m", "Within Q e o e m"),
                ("Within Q e o p m", "Within Q e o p x"),
                ("Within Q e o p x", "Smaller Q e o p x"),
                ("CountEven Q e o c", "CountEven Q e o s"),
                ("OPSeparate Q e o i x z m", "OPSeparate Q e o i x z x"),
                ("CountDvd Q e o n d", "CountDvd Q e o d n"),
                ("¬ SameRow Q q p", "SameRow Q q p"),
                ("¬ SameRow Q r q", "¬ SameRow Q r p"),
                ("CountDvd Q e o d u", "CountDvd Q e o p u"),
                ("¬ CountDvd Q e o p b", "CountDvd Q e o p b"),
                ("CountDvd Q e o r n", "CountDvd Q e o q n"),
                ("CountDvd Q e o n m ↔ Divides", "CountDvd Q e o n m → Divides"),
                ("CommonGenerator Q e o i d z g", "CommonGenerator Q e o i d d g"),
                ("IntrinsicSum Q x i z", "IntrinsicSum Q i i z"),
                ("CongruentCount Q e o a v e ↔ CountDvd Q e o b n", "CountDvd Q e o b n"),
                ("am_mul Q e o j j x → CountDvd Q e o m x", "CountDvd Q e o m j"),
                ("→ ¬ SameRow Q u a)", "→ SameRow Q u a)"),
                ("am_mul Q e o a a h →\n      Smaller Q e o h n", "Smaller Q e o a n"),
                ("Smaller Q e o y q ∧ am_mul Q e o y y c", "Smaller Q e o y x ∧ am_mul Q e o y y c"),
                ("IntrinsicSum Q v u x → am_mul Q e o u u h", "IntrinsicSum Q m u x"),
                ("CountDvd Q e o g y ↔ ∃ x a", "CountDvd Q e o g y → ∃ x a"),
                ("Smaller Q e o j q ∧ CountDvd Q e o g y", "CountDvd Q e o g y"),
                ("Smaller Q e o j q ∧ ¬ CountDvd Q e o g y", "Smaller Q e o j q"),
                ("Smaller Q e o p x ∧ CountDvd Q e o p b", "Smaller Q e o x p"),
                ("CountDvd Q e o v a → DivisorRead Q e o a c s", "DivisorRead Q e o a c s"),
                ("CountDvd Q e o b n → SameRow Q j e", "CountDvd Q e o b n → SameRow Q j d"),
                ("SameRow Q m z →\n      DivisorRead Q e o m j u", "DivisorRead Q e o m j u"),
                ("¬ IntrinsicSum Q a a u", "IntrinsicSum Q a a u"),
                ("am_mul Q e o a v u → Within Q e o t v", "am_mul Q e o a v u → Within Q e o d v"),
                ("am_mul Q e o t h y → Smaller Q e o y s", "am_mul Q e o d h y → Smaller Q e o y s"),
                ("¬ am_mul Q e o t a u", "¬ am_mul Q e o d a u"),
                ("Within Q e o g v ∧ ¬ CountDvd Q e o l v", "Within Q e o g v"),
                ("am_mul Q e o g h y → Smaller Q e o y s", "am_mul Q e o t h y → Smaller Q e o y s"),
                ("CountCoprime Q e o q b ∧", "CountCoprime Q e o q q ∧"),
                ("CountMultiplicity Q e o r s d", "CountMultiplicity Q e o r s e"),
                ("Smaller Q e o z q → (CountDvd", "(CountDvd"),
                ("CountDvd Q e o q s ↔ CongruentCount Q e o p y v", "CountDvd Q e o q s"),
                ("OPLiftHit Q e o d h p q y ↔ SameRow Q y v", "OPLiftHit Q e o d h p q y"),
                ("¬ OPLiftHit Q e o d h p q e", "OPLiftHit Q e o d h p q e"),
                ("am_mul Q e o q n s ↔ SameRow Q t b", "am_mul Q e o q n s → SameRow Q t b"),
                ("Divides Q e o i l n ↔ CongruentCount", "Divides Q e o i r n ↔ CongruentCount"),
                ("am_star Q e o i j ∧ IntrinsicSum Q x i u", "SameRow Q i j ∧ IntrinsicSum Q x i u"),
                ("rpow_at Q e o a h m → CongruentCount Q e o p m e", "CongruentCount Q e o p m e"),
                ("CountDvd Q e o v j ∧ CountDvd Q e o d j", "CountDvd Q e o r j ∧ CountDvd Q e o d j"),
                ("¬ am_mul Q e o g a u", "am_mul Q e o g a u"),
                ("am_mul Q e o a v u → Smaller Q e o g v", "am_mul Q e o a v u → Within Q e o g v"),
                ("am_mul Q e o t h y → Smaller Q e o y n", "am_mul Q e o t h y → Smaller Q e o y s"),
                ("SameRow Q a s → IntrinsicSum Q d e p ∨", "IntrinsicSum Q d e p ∨"),
                ("am_mul Q e o d r s → Smaller Q e o a s", "am_mul Q e o d r s → Within Q e o a s"),
                ("am_mul Q e o t t d ∧ am_mul Q e o t d x", "am_mul Q e o t t d ∧ am_mul Q e o t d d"),
                ("am_mul Q e o d r s ∧ Smaller Q e o a s", "am_mul Q e o d r s ∧ Within Q e o a s"),
                ("rpow_at Q e o d k r → rpow_at Q e o a r x", "rpow_at Q e o a r x"),
                ("Smaller Q e o g p ∧ CongruentCount Q e o g p e", "Smaller Q e o g p"),
                ("am_mul Q e o t v y → Smaller Q e o x y", "am_mul Q e o t v y → Within Q e o x y"),
                ("am_mul Q e o a p b → am_mul Q e o t n z", "am_mul Q e o a p b → am_mul Q e o d n z"),
                ("am_mul Q e o t n z → Smaller Q e o b z", "am_mul Q e o t n z → Within Q e o b z"),
                ("am_mul Q e o g r y → Within Q e o y u →", "am_mul Q e o g r y →"),
                ("IntrinsicSum Q u h m → Within Q e o m l →", "IntrinsicSum Q u h m → Within Q e o m m →"),
                ("CongruentCount Q e o d p e → SameRow Q p b", "CongruentCount Q e o d p e → SameRow Q p e"),
                ("SameRow Q p q ∨ (SameRow Q p e ∧ SameRow Q q b)", "SameRow Q p q ∨ SameRow Q p e"),
                ("Smaller Q e o m d ∧ Smaller Q e o d u", "Smaller Q e o m d ∧ Smaller Q e o u d"),
                ("CountDvd Q e o m u ∧\n", "CountDvd Q e o m x ∧\n"),
                ("¬ Within Q e o f' s", "Within Q e o f' s"),
                ("CountCover Q e o p ↔ OPImmediate Q e o a b", "CountCover Q e o p → OPImmediate Q e o a b"),
                ("(¬ CountCover Q e o n)", "CountCover Q e o n"),
                ("Smaller Q e o m q ∧ Smaller Q e o p q", "Smaller Q e o m q"),
                ("CountDvd Q e o q t ∧ CongruentCount Q e o q y z", "CountDvd Q e o q t"),
                ("Within Q e o q a ∧ Smaller Q e o q n", "Smaller Q e o q n"),
                ("CountDvd Q e o p n ∧ Within Q e o s b", "CountDvd Q e o p n"),
                ("OPDivisorCycle Q e o n p →", "OPDivisorCycle Q e o n p ∨"),
                ("am_mul Q e o y n z → Smaller Q e o j z", "am_mul Q e o y n z → Within Q e o j z"),
                ("OPGapState Q e o u v k ↔ OPGapGenerated", "OPGapState Q e o u v k → OPGapGenerated"),
                ("CountCover Q e o n ↔ ¬ OPGapHit", "CountCover Q e o n ↔ OPGapHit"),
                ("CountEven Q e o x ∧ ¬ OPGapHit", "CountEven Q e o x ∧ OPGapHit"),
                ("OPGapClear Q e o m y z ∧", "OPGapClear Q e o m y y ∧"),
                ("OPGapClear Q e o m x z", "OPGapClear Q e o m x x"),
                ("OPExactDonor Q e o r x ∨ OPFreePeriod", "OPExactDonor Q e o r x ∧ OPFreePeriod"),
                ("CongruentCount Q e o r x e ∧ ¬ CongruentCount Q e o t x e",
                 "CongruentCount Q e o r x e ∧ CongruentCount Q e o t x e"),
                ("am_mul Q e o p m n ∧ OPTwoDonors", "am_mul Q e o p m n ∧ OPExactDonor"),
                ("OPFaceRead Q e o i t u q → am_mul Q e o p q n",
                 "OPFaceRead Q e o i z u q → am_mul Q e o p q n"),
                ("OPFaceRead Q e o i z u p ∧ OPFaceRead Q e o i t u q",
                 "OPFaceRead Q e o i z u p ∧ OPFaceRead Q e o i t u p"),
                ("SameRow Q p q ↔ Associate Q e o i u v", "SameRow Q p q → Associate Q e o i u v"),
                ("CountCover Q e o n ↔ OPTwoFaces", "CountCover Q e o n → OPTwoFaces"),
                ("OPFaceCopies Q e o i n k c z t", "OPFaceCopies Q e o i n k c z z"),
                ("OPWeightScan Q e o r x i u → OPScaledCorrection Q e o r t x i u",
                 "OPWeightScan Q e o r x i u → OPScaledCorrection Q e o r t x u i"),
                ("CongruentCount Q e o r i v ∧", "CongruentCount Q e o r u v ∧"),
                ("IntrinsicSum Q i b' z ∧ Within Q e o r b'", "IntrinsicSum Q i b' z ∧ Within Q e o e b'"),
                ("OPWeightScan Q e o r x d u → CountDvd Q e o d l", "OPWeightScan Q e o r x d u → CountDvd Q e o u l"),
                ("Within Q e o l j ∧ Smaller Q e o z r", "Within Q e o d j ∧ Smaller Q e o z r"),
                ("DivisorRead Q e o v c a → Within Q e o a r", "DivisorRead Q e o v c a → Within Q e o e r"),
                ("am_mul Q e o y n z ∧ Smaller Q e o u z", "am_mul Q e o y n z ∧ Within Q e o u z"),
                ("Within Q e o r x → CountDvd Q e o r h", "Within Q e o r x → CountDvd Q e o r y"),
                ("CountCoprime Q e o a p ↔ Smaller Q e o m p", "CountCoprime Q e o a p ↔ Within Q e o m p"),
                ("rc_count Q e o v ∧ OPBandValue Q e o m v", "rc_count Q e o v ∧ OPBandValue Q e o v v"),
                ("CongruentCount Q e o p v e ↔ Smaller Q e o m p", "CongruentCount Q e o p v e → Smaller Q e o m p"),
                ("CongruentCount Q e o p u e ↔ Smaller Q e o n p", "CongruentCount Q e o p v e ↔ Smaller Q e o n p"),
                ("OPBandValue Q e o m v ∧ OPResidueBand Q e o m x", "OPBandValue Q e o m v ∧ OPResidueBand Q e o x x"),
                ("CountMultiplicity Q e o w' x j' ∧ CountMultiplicity Q e o a' x j'",
                 "CountMultiplicity Q e o w' x j' ∧ CountMultiplicity Q e o a' x a'"),
                ("CountDvd Q e o w' i ∧ CountDvd Q e o w' z", "CountDvd Q e o w' i ∧ CountDvd Q e o w' v"),
                ("CongruentCount Q e o i f' e ∧ Smaller Q e o r f'",
                 "CongruentCount Q e o i f' e ∧ Within Q e o r f'"),
                ("∃ v, OPBandProjector Q e o m v", "∃ v, OPBandProjector Q e o v v"),
                ("CountGCD Q e o u n p ∧ CountGCD Q e o v n q", "CountGCD Q e o v n p ∧ CountGCD Q e o u n q"),
                ("(¬ CountDvd Q e o n v) ↔ Smaller Q e o m p", "(¬ CountDvd Q e o n v) ↔ Within Q e o m p"),
                ("(¬ CongruentCount Q e o n u e) ∧ CongruentCount Q e o n v u",
                 "CongruentCount Q e o n u e ∧ CongruentCount Q e o n v u"),
                ("(¬ CountDvd Q e o n v) ↔ CongruentCount Q e o n v e", "(¬ CountDvd Q e o n v) → CongruentCount Q e o n v e"),
                ("Within Q e o m c → OPBandProjector Q e o m v", "Within Q e o m x → OPBandProjector Q e o m v"),
                ("Within Q e o r z ∧ ¬ CongruentCount Q e o z r e",
                 "Within Q e o r z ∧ CongruentCount Q e o z r e"),
                ("(¬ CongruentCount Q e o z r e) → Within Q e o z h", "Within Q e o z h"),
                ("OPExactAt Q e o r x q → Within Q e o q l", "OPExactAt Q e o r x q → Within Q e o q t"),
                ("CountPrime Q e o p → ¬ OPDivisorCycle Q e o n p", "CountPrime Q e o p → OPDivisorCycle Q e o n p"),
                ("am_mul Q e o a p b →\n      Smaller Q e o b s", "am_mul Q e o a p b → Within Q e o b s"),
                ("∃ u, OPBatch Q e o a b n u", "∃ u, OPBatch Q e o b a n u"),
                ("CountDvd Q e o d b → OPBatch Q e o a b n u", "OPBatch Q e o a b n u"),
                ("CountDvd Q e o p g ↔ Smaller Q e o m p", "CountDvd Q e o p g ↔ Within Q e o m p"),
                ("CountDvd Q e o s g ↔ Smaller Q e o m s ∧ CountCover Q e o s",
                 "CountDvd Q e o s g ↔ Smaller Q e o m s"),
                ("∃ y, OPDoubleBand Q e o d n y", "∃ y, OPDoubleBand Q e o n d y"),
                ("OPDoubleBand Q e o d n y → (¬ SameRow Q y e)", "OPDoubleBand Q e o d n y → SameRow Q y e"),
                ("∀ y, OPDoubleBand Q e o d n y → ¬ SameRow Q y e", "∃ y, OPDoubleBand Q e o d n y ∧ ¬ SameRow Q y e"),
                ("CountDvd Q e o s y ↔ Smaller Q e o n x ∧ Within Q e o x z", "CountDvd Q e o s y ↔ Within Q e o n x"),
                ("OPDoubleBand Q e o d k y → CountCoprime Q e o u y", "OPDoubleBand Q e o d k y → CountCoprime Q e o y y"),
                ("OPFirstRow Q e o i x p ∧ ¬ OPColumnReturn Q e i x p",
                 "OPFirstRow Q e o i x p ∧ OPColumnReturn Q e i x p"),
                ("OPFirstRow Q e o j x q → SameRow Q p q", "OPFirstRow Q e o i x q → SameRow Q p q"),
                ("OPColumnReturn Q e i x p ↔ OPTwoFaces Q e o i z t",
                 "OPColumnReturn Q e i x p → OPTwoFaces Q e o i z t"),
                ("∀ j, Turn Q e o j → OPFirstRow Q e o j x p ∧ OPColumnReturn Q e j x p",
                 "∀ j, Turn Q e o j → OPFirstRow Q e o j x p"),
                ("OPOffAgreement Q e o p m x v", "OPOffAgreement Q e o p m x x"),
                ("OPOffAgreement Q e o p m x y → Within Q e o b l", "OPOffAgreement Q e o p m x y → Within Q e o g l"),
                ("OPOffAgreement Q e o p m x y ∧ CountCoprime Q e o p n",
                 "OPOffAgreement Q e o p m x y ∧ CountCoprime Q e o p e"),
                ("Smaller Q e o n k ∧ am_mul Q e o n k c", "Within Q e o n k ∧ am_mul Q e o n k c"),
                ("Smaller Q e o m u ∧ Smaller Q e o m v", "Smaller Q e o m u"),
                ("CountCover Q e o q ∧ CountDvd Q e o q s", "CountDvd Q e o q s"),
                ("am_mul Q e o j h u ∧ am_mul Q e o k g u", "am_mul Q e o j h u"),
                ("Smaller Q e o m p ∧ Smaller Q e o m q ∧", "Smaller Q e o m p ∧"),
                ("NormAt Q e o u v ∧ Divides Q e o i u z", "NormAt Q e o u v"),
                ("SameRow Q x y ↔ SameRow Q n m", "SameRow Q x y ↔ n = m"),
                ("z r q p b l m n t", "z r q p b l m n z"),
                ("IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C", "IntrinsicSum Q A B s"),
                ("o h g g b y k →", "o g h g b y k →"),
                ("o h g g u Y₂ K₂", "o h g g k Y₂ K₂"),
                ("DivisorRead Q e o v c s ∧\n          TripleTrace", "TripleTrace"),
                ("¬ Via Q e o (Gaussian Q e o i)", "Via Q e o (Gaussian Q e o i)"),
                ("∀ g u y j, Divides Q e o i u z →", "∀ g u y j, Divides Q e o i u u →"),
                ("Contact.Row (OPNames Q o) c b ∧ ¬ c = b", "Contact.Row (OPNames Q o) c b"),
                ("Contact.Row Q c b ∧ ¬ c = b", "Contact.Row Q c b"),
                ("hs_member K L (OPLaws Q e o)", "OPLaws Q e o")):
            with self.subTest(original=original):
                self.assertIn(original, source)
                with self.assertRaisesRegex(ValueError, "Changed public claim"):
                    audit.public_claims(source.replace(original, changed, 1))

    def test_pinned_counts(self):
        self.assertEqual(len(audit.declarations(audit.files())), 849)
        with patch.object(audit, "LEDGER", "changed"):
            with self.assertRaisesRegex(ValueError, "Changed count ledger"):
                audit.files()

    def test_path_suppliers(self):
        self.assertEqual([p.stem for p in audit.row_sources()], ["RHResidualEdge", "RHResidualCover"])
        self.assertEqual(audit.imports(audit.files("OPRowPacket")[-1]),
                         ["OPNameRepeat", "RHResidualCover", "RHDiamond", "RHTripleReading"])
        for name in audit.PATH_READINGS:
            with self.subTest(name=name), patch.dict(audit.PATH_READINGS, {name: "changed"}):
                with self.assertRaisesRegex(ValueError, "Changed " + name):
                    list(audit.row_sources())

    def test_imports(self):
        self.assertEqual(audit.imports(audit.files("OPParity")[-1]), ["CountReturn"])
        for name in ("Mathlib", "Std", "Lean", "Init", "CountModel", "HBReturn"):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "Unapproved"):
                audit.lock.local_header(f"import {name}\nset_option autoImplicit false\n", {"CountReturn"})

    def test_changed_supplier(self):
        name = audit.NS + "divisor_prime"
        with self.assertRaisesRegex(ValueError, "Changed predecessor"):
            audit.suppliers({name: [name, "theorem", "changed", [], []]}, {})
        with self.assertRaisesRegex(ValueError, "Changed recording"):
            audit.suppliers({}, {name: [name, [], []]})


class GuardControls(unittest.TestCase):
    def exercise(self, name="OPParity", peak=800, write=True, persistent=False):
        with TemporaryDirectory() as folder, patch.object(audit, "peak_mib", return_value=peak):
            source = Path(folder) / (name + ".lean")
            source.write_text("test")
            obj = source.with_suffix(".olean")
            attempts = []

            def supervise(cmd, fd):
                self.assertEqual(source.read_text(), "test")
                self.assertFalse(obj.exists())
                attempts.append((cmd, fd))
                if write:
                    obj.write_text("object")
                if persistent or len(attempts) == 1:
                    raise RuntimeError("Resident memory is unavailable or above the guard threshold.")
                return 0

            guard = SimpleNamespace(Stopped=RuntimeError, RSS_MB=9536, supervise=supervise)
            with patch("builtins.print"):
                if peak <= 0 or peak >= guard.RSS_MB or name == "CheckOP" or not write or persistent:
                    with self.assertRaises(RuntimeError):
                        audit.compile_source(SimpleNamespace(guard=guard), 7, source, "lean")
                else:
                    self.assertEqual(audit.compile_source(SimpleNamespace(guard=guard), 7, source, "lean"), 0)
            return attempts

    def test_discard_before_fresh_attempt(self):
        self.assertEqual(self.exercise(), [("lean", 7)] * 2)
        self.assertEqual(len(self.exercise(persistent=True)), 4)

    def test_never_retry_audit_or_unconfirmed_peak(self):
        for options in ({"name": "CheckOP"}, {"peak": 0}, {"peak": 9536}, {"write": False}):
            with self.subTest(options=options):
                self.assertEqual(len(self.exercise(**options)), 1)


class ComparisonInventory(unittest.TestCase):
    """Mutate only in-memory copies of the package's saved kernel output."""

    @classmethod
    def setUpClass(cls):
        cls.raw = read_kernel(audit.SAVED)
        cls.summary = audit.inventory(cls.raw)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.rows, self.records, self.groups, _, _ = self.kernel
        self.data = {r[0]: r for r in self.rows}
        self.args = {r[0]: r[1] for r in self.records}

    def rejected(self, message):
        with self.assertRaisesRegex(ValueError, message):
            audit.inventory(json.dumps(self.kernel).encode())

    def test_saved_sources_and_inventory(self):
        self.assertEqual(self.summary, json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.summary["other_helpers"], [])
        self.assertEqual(self.args[audit.ENTRY], self.args[audit.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])
        self.assertGreater(self.summary["model_nat_declarations"], 0)
        self.assertIn(audit.ENTRY, audit.lock.closure(self.data, audit.MODEL))

    def test_name_counterexample_is_independent(self):
        anchor = audit.lock.closure(self.data, audit.lock.ANCHOR)
        names = audit.lock.closure(self.data, audit.NS + "op_name_repeat")
        arithmetic = audit.lock.closure(self.data, audit.NS + "op_laws")
        local = {n for n in audit.declarations(audit.files())
                 if n.startswith(audit.NS + "op_name_") or n == audit.NS + "OPNames"}
        matches = {audit.NS + "op_name_" + suffix for suffix in
                   ("axis.match_1", "axis.match_2", "views_down.match_1",
                    "views_down.match_2", "repeat.match_1")}
        self.assertEqual(names, anchor | local | matches)
        self.assertTrue(arithmetic.isdisjoint(local | matches))
        for n in matches:
            self.assertEqual(self.data[n][1], "definition")
            self.assertTrue(set(self.data[n][3]) <= anchor | local)
        self.assertIn("¬c = b", self.data[audit.MODEL][2])
        self.assertIn("∀ (u : X), Contact.A Q u b", self.data[audit.MODEL][2])

    def test_paths_are_the_original_observations(self):
        for label, observations in (
                ("op_row_diamond", ("Via", "PairTrace", "PacketStep", "CellStep", "CellRatio")),
                ("op_row_cube", ("CubeReading", "CubePath", "TripleTrace", "NormStep", "CellRatio")),
                ("op_scans_far", ("Via", "CubePath", "DivisorRead", "PairTrace", "TripleTrace")),
                ("op_via_far", ("Via", "Divides", "PacketStep", "CoverStep"))):
            scope = audit.lock.closure(self.data, audit.NS + label)
            self.assertTrue({audit.NS + name for name in observations} <= scope)
            self.assertFalse(any(name.endswith(".DistinctAxis") for name in scope))
            self.assertNotIn(audit.NS + "OPNames", scope)
            self.assertNotIn(audit.FIELD, scope)

    def test_nonrecursive_images(self):
        for result in ("op_relative", "op_image_far", "op_image_prescribe"):
            scope = audit.lock.closure(self.data, audit.NS + result)
            self.assertIn(audit.NS + "CountCover", scope)
            for helper in ("CountPrime", "PrimeEquation", "count_prime_factor", "op_sieve",
                           "op_avoid", "op_far", "op_unbounded"):
                self.assertNotIn(audit.NS + helper, scope)
        fresh = audit.lock.closure(self.data, audit.NS + "op_image_far")
        for helper in ("OPImmediate", "ImmediateRowImage", "count_action_cover"):
            self.assertIn(audit.NS + helper, fresh)

    def test_additive_obstructions(self):
        for name in ("OPGapGenerated", "OPGapHit", "OPGapStep"):
            scope = audit.lock.closure(self.data, audit.NS + name)
            for helper in ("CountDvd", "CountPrime", "CountCover", "OPGapState"):
                self.assertNotIn(audit.NS + helper, scope)
            self.assertNotIn(audit.JOINT + "am_mul", scope)
        generated = audit.lock.closure(self.data, audit.NS + "OPGapGenerated")
        self.assertIn(audit.NS + "OPGapStep", generated)
        for name in ("op_column_unique", "op_gap_column", "op_gap_escape"):
            scope = audit.lock.closure(self.data, audit.NS + name)
            self.assertIn(audit.NS + "CountCover", scope)
            for helper in ("CountPrime", "PrimeEquation", "count_prime_factor", "op_line", "op_sieve"):
                self.assertNotIn(audit.NS + helper, scope)

    def test_cycle_premises(self):
        scope = audit.lock.closure(self.data, audit.NS + "OPDivisorCycle")
        self.assertIn(audit.JOINT + "rpow_at", scope)
        for helper in ("DivisorRead", "CountPrime"):
            self.assertIn(audit.NS + helper, scope)
        for helper in ("CountCoprime", "Within", "Smaller", "op_cycle_back", "op_cycle_cases"):
            self.assertNotIn(audit.NS + helper, scope)
        for name in ("op_cycle_cases", "op_cycle_back", "op_prime_sevenths"):
            scope = audit.lock.closure(self.data, audit.NS + name)
            self.assertNotIn(audit.NS + "op_prime_cubic", scope)

    def test_faces_without_prime_predicate(self):
        only = audit.lock.closure(self.data, audit.NS + "OPTwoFaces")
        for name in ("Gaussian", "NormAt", "Associate"):
            self.assertIn(audit.NS + name, only)
        for name in ("CountPrime", "CountCover", "OPFaceRead", "PrimeEquation", "OPGapHit"):
            self.assertNotIn(audit.NS + name, only)
        for result in ("op_face_product", "op_face_class", "op_face_realize", "op_face_only",
                       "op_face_copies", "op_face_transfer", "op_face_far"):
            scope = audit.lock.closure(self.data, audit.NS + result)
            for name in ("CountPrime", "PrimeEquation", "count_prime_factor", "op_sieve", "op_line"):
                self.assertNotIn(audit.NS + name, scope)
            self.assertIn(audit.NS + "OPFaceRead", scope)

    def test_exact_contributions(self):
        scope = audit.lock.closure(self.data, audit.NS + "OPTwoDonors")
        for name in ("OPExactAt", "CountMultiplicity", "CountPrime", "DivisorRead"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_cycle_two", "OPFreePeriod", "OPDivisorCycle", "op_cube_two"):
            self.assertNotIn(audit.NS + name, scope)
        scope = audit.lock.closure(self.data, audit.NS + "op_cycle_two")
        for name in ("op_free_lift", "op_return_once", "op_donor_length_free", "op_weight_bound",
                     "op_square_linear", "op_square_cancel", "op_split_read"):
            self.assertIn(audit.NS + name, scope)

    def test_full_scan_and_consequences(self):
        scope = audit.lock.closure(self.data, audit.NS + "OPWeightScan")
        for name in ("OPFullBlock", "CountPrime", "DivisorRead"):
            self.assertIn(audit.NS + name, scope)
        for name in ("OPCorrection", "CongruentCount", "op_cycle_weight", "OPTwoDonors"):
            self.assertNotIn(audit.NS + name, scope)
        scope = audit.lock.closure(self.data, audit.NS + "op_prime_narrow")
        for name in ("op_square_excluded", "op_scale_witness", "op_cycle_floor"):
            self.assertIn(audit.NS + name, scope)
        for name in ("op_prime_sevenths", "op_cycle_weight"):
            self.assertNotIn(audit.NS + name, scope)

    def test_transfers_without_prime_predicate(self):
        scope = audit.lock.closure(self.data, audit.NS + "OPOffAgreement")
        for name in ("CountDvd", "CongruentCount"):
            self.assertIn(audit.NS + name, scope)
        for name in ("CountPrime", "CountCover", "Gaussian", "PrimeEquation", "OPGapClear"):
            self.assertNotIn(audit.NS + name, scope)
        for result in ("op_off_exact", "op_off_read", "op_off_transfer", "op_off_quadratic"):
            scope = audit.lock.closure(self.data, audit.NS + result)
            for name in ("CountPrime", "PrimeEquation", "op_line", "op_sieve"):
                self.assertNotIn(audit.NS + name, scope)

    def test_band_value_before_identification(self):
        scope = audit.lock.closure(self.data, audit.NS + "OPBandValue")
        for name in ("OPRowProduct", "OPResidueBand"):
            self.assertIn(audit.NS + name, scope)
        for name in ("rpow_at", "am_mul"):
            self.assertIn(audit.JOINT + name, scope)
        for name in ("CountPrime", "CountCover", "CongruentCount", "op_band_test"):
            self.assertNotIn(audit.NS + name, scope)
        build = audit.lock.closure(self.data, audit.NS + "op_band_value")
        back = audit.lock.closure(self.data, audit.NS + "op_band_back")
        for scope in (build, back):
            for name in ("CountPrime", "PrimeEquation", "op_prime_return", "op_sieve"):
                self.assertNotIn(audit.NS + name, scope)
        forward = audit.lock.closure(self.data, audit.NS + "op_band_forward")
        for name in ("op_prime_return", "op_multiple_return", "op_pair_dvd"):
            self.assertIn(audit.NS + name, forward)

    def test_repeated_lengths_precede_cycle(self):
        pair = audit.lock.closure(self.data, audit.NS + "op_length_pair")
        for name in ("op_pure_length", "op_pure_order", "op_length_rest", "op_length_complement"):
            self.assertIn(audit.NS + name, pair)
        for name in ("op_cycle_index", "op_cycle_once", "OPExactAt", "op_cube_two"):
            self.assertNotIn(audit.NS + name, pair)
        cycle = audit.lock.closure(self.data, audit.NS + "op_cube_index")
        for name in ("op_cycle_index", "op_idempotent_sum", "op_length_repeat", "op_cycle_base"):
            self.assertIn(audit.NS + name, cycle)

    def test_projector_before_its_readings(self):
        form = audit.lock.closure(self.data, audit.NS + "OPBandProjector")
        for name in ("OPRowProduct", "OPResidueBand", "rpow_at", "am_mul", "CountDvd"):
            self.assertIn(audit.supplier_name(name), form)
        build = audit.lock.closure(self.data, audit.NS + "op_projector_exists")
        for scope in (form, build):
            for name in ("CountPrime", "CountCover", "op_prime_return", "op_projector_nonzero"):
                self.assertNotIn(audit.NS + name, scope)
        self.assertNotIn(audit.NS + "CongruentCount", form)
        window = audit.lock.closure(self.data, audit.NS + "op_projector_window")
        full = audit.lock.closure(self.data, audit.NS + "op_projector_unbounded")
        self.assertIn(audit.NS + "op_partial", window)
        self.assertNotIn(audit.NS + "op_projector_end", window)
        self.assertIn(audit.NS + "op_projector_end", full)
        self.assertNotIn(audit.NS + "op_partial", full)

    def test_orbit_bounds_before_divisor_cycle(self):
        bound = audit.lock.closure(self.data, audit.NS + "op_orbit_bound")
        for name in ("op_peak_constant", "op_quarter_lift", "op_word_match", "op_orbit_cancel"):
            self.assertIn(audit.NS + name, bound)
        for name in ("DivisorRead", "OPExactAt", "op_root_exhaust", "op_cycle_two"):
            self.assertNotIn(audit.NS + name, bound)
        strict = audit.lock.closure(self.data, audit.NS + "op_prime_strict")
        for name in ("op_root_exhaust", "op_length_repeat", "op_orbit_bound", "op_cycle_two",
                     "op_repeated_size", "op_cycle_cases", "op_no_cycle"):
            self.assertIn(audit.NS + name, strict)
        for name in ("op_cycle_weight", "op_prime_narrow", "op_cube_weight"):
            self.assertNotIn(audit.NS + name, strict)

    def test_norm_product_before_prime_tests(self):
        build = audit.lock.closure(self.data, audit.NS + "op_batch_exists")
        for name in ("CountPrime", "CountGCD", "OPBandProjector", "CountCover"):
            self.assertNotIn(audit.NS + name, build)
        split = audit.lock.closure(self.data, audit.NS + "op_batch_extract")
        self.assertIn(audit.NS + "op_batch_hit", split)
        self.assertNotIn(audit.NS + "op_batch_once", split)
        self.assertNotIn(audit.NS + "op_projector_unit", split)
        once = audit.lock.closure(self.data, audit.NS + "op_batch_once")
        self.assertIn(audit.NS + "op_ordered_roots", once)
        self.assertNotIn(audit.NS + "OPBandProjector", once)
        unit = audit.lock.closure(self.data, audit.NS + "op_batch_unit")
        self.assertIn(audit.NS + "op_batch_include", unit)
        self.assertNotIn(audit.NS + "op_batch_hit", unit)

    def test_double_band_construction_and_both_directions(self):
        for root in ("OPDoubleBand", "op_double_band_exists", "op_projector_live"):
            build = audit.lock.closure(self.data, audit.NS + root)
            for name in ("CountPrime", "CountCover", "op_band_all", "op_batch_hit"):
                self.assertNotIn(audit.NS + name, build)
        recover = audit.lock.closure(self.data, audit.NS + "op_double_band_hit")
        keep = audit.lock.closure(self.data, audit.NS + "op_double_band_keep")
        self.assertIn(audit.NS + "op_projector_fifth", recover)
        self.assertNotIn(audit.NS + "op_projector_fifth", keep)
        for path in (recover, keep):
            self.assertIn(audit.NS + "op_double_band_order", path)
        unbounded = audit.lock.closure(self.data, audit.NS + "op_double_band_unbounded")
        for name in ("op_double_band_exists", "op_double_band_keep", "op_double_band_hit"):
            self.assertIn(audit.NS + name, unbounded)

    def test_return_and_first_encounter_are_independent(self):
        for name in ("OPColumnReturn", "OPFirstRow"):
            scope = audit.lock.closure(self.data, audit.NS + name)
            for term in ("CountPrime", "CountDvd", "CountCover", "PrimeEquation", "NormAt",
                         "OPBandProjector", "OPBatch"):
                self.assertNotIn(audit.NS + term, scope)
        for root in ("op_column_exists", "op_first_row_whole"):
            scope = audit.lock.closure(self.data, audit.NS + root)
            self.assertNotIn(audit.NS + "CountPrime", scope)
        supply = audit.lock.closure(self.data, audit.NS + "op_first_row_far")
        self.assertIn(audit.NS + "op_far", supply)
        self.assertNotIn(audit.NS + "op_first_row_whole", supply)
        split = audit.lock.closure(self.data, audit.NS + "op_first_row_split")
        self.assertIn(audit.NS + "op_five_gap", split)
        identify = audit.lock.closure(self.data, audit.NS + "op_first_row_return")
        self.assertNotIn(audit.NS + "op_first_row_far", identify)
        self.assertNotIn(audit.NS + "op_first_row_split", identify)

    def test_every_supplier(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for result, suppliers in audit.ROUTES.items():
            for supplier in suppliers:
                scope = scopes[audit.NS + result]
                scope.remove(audit.supplier_name(supplier))
                with self.subTest(result=result, supplier=supplier), self.assertRaisesRegex(
                        ValueError, "Missing proof path"):
                    audit.paths(scopes)
                scope.add(audit.supplier_name(supplier))

    def test_distinct_cutoffs(self):
        scopes = {n: audit.lock.closure(self.data, n) for n in audit.declarations(audit.files())}
        for result, forbidden in (("op_avoid", "op_sieve"), ("op_sieve", "op_avoid"),
                                  ("op_line", "op_sieve"), ("op_scan", "op_perfect"),
                                  ("op_third", "op_other"), ("op_scaled", "op_excess"),
                                  ("op_window", "op_two_passes"),
                                  ("op_chain_product", "op_power_cancel"), ("op_force", "op_third"),
                                  ("op_short_window", "op_avoid"),
                                  ("op_multiple_gap", "op_short_window"), ("op_nested", "op_avoid"),
                                  ("op_product", "op_nested"), ("op_dichotomy", "op_pair"),
                                  ("op_even_source", "op_supplies"), ("op_supplies", "op_even_source"),
                                  ("op_shape", "op_shape_return"), ("op_shape_return", "op_shape"),
                                  ("op_special", "op_avoid"), ("op_exchange", "op_special"),
                                  ("op_single_root", "op_far"), ("op_far", "op_unbounded"),
                                  ("op_prime_limit", "op_large"), ("op_outside", "op_far"),
                                  ("op_earlier", "op_sieve"), ("op_history", "op_far"),
                                  ("op_previous_factors", "op_history"), ("op_perfect_history", "op_sieve"),
                                  ("op_donor", "op_donor_return"),
                                  ("op_donor_return", "op_donor"),
                                  ("op_power_hit", "op_even_hit"),
                                  ("op_incoming", "op_special"),
                                  ("op_exceptional", "op_turn_hit"),
                                  ("op_folded", "op_sieve"),
                                  ("op_avoid_all", "op_far"),
                                  ("op_first", "op_first_gcd"),
                                  ("op_first_gcd", "op_first"),
                                  ("op_first_far", "op_repeat_pattern"),
                                  ("op_repeat_pattern", "op_first_far"),
                                  ("op_full_hits", "op_first_far"),
                                  ("op_double_order", "op_turn_hit"),
                                  ("op_turn_hit", "op_both_classes"),
                                  ("op_both_removed", "op_special"),
                                  ("op_coprime_product", "op_special"),
                                  ("op_length_dvd", "op_five_hit"),
                                  ("op_length_cofactor", "op_five_source"),
                                  ("op_remove_group", "op_both_removed"),
                                  ("op_fourth_five", "op_thresholds"),
                                  ("op_three_passes", "op_special"),
                                  ("op_thresholds", "op_fourth_five"),
                                  ("op_four_primes", "op_remove_group"),
                                  ("op_next", "op_history"),
                                  ("op_history_window", "op_short_window"),
                                  ("op_prescribe", "op_first_far"),
                                  ("op_gap_product", "op_first"),
                                  ("op_triple_class", "op_special"),
                                  ("op_nine_or_fourth", "op_four_primes"),
                                  ("op_mirror_pair_gap", "op_five_class"),
                                  ("op_five_class", "op_special"),
                                  ("op_five_outside", "op_avoid_all"),
                                  ("op_five_gap", "op_five_outside"),
                                  ("op_partial", "op_first_far"),
                                  ("op_even_divisor_root", "op_single_root"),
                                  ("op_three_pieces", "op_history"),
                                  ("op_smaller_return", "op_even_root"),
                                  ("op_whole_cofactor", "op_partial"),
                                  ("op_three_returns", "op_whole_cofactor"),
                                  ("op_supply_pair", "op_special"),
                                  ("op_supply_triple", "op_fourth"),
                                  ("op_fourth", "op_four_primes"),
                                  ("op_ten_window", "op_history_window"),
                                  ("op_reduced", "op_completion"),
                                  ("op_completion", "op_exchange"),
                                  ("op_reduce_odd", "op_rebuild"),
                                  ("op_rebuild", "op_fourth"),
                                  ("op_odd_test", "op_half_column"),
                                  ("op_gap_exponent", "op_odd_test"),
                                  ("op_return_order", "op_square_length"),
                                  ("op_return_converse", "op_return_order"),
                                  ("op_square_cycle", "op_double_split"),
                                  ("op_double_special", "op_double_turn"),
                                  ("op_double_period", "op_double_split"),
                                  ("op_double_growth", "op_square_cycle"),
                                  ("op_double_scan", "op_pure_scan"),
                                  ("op_not_double_power", "op_not_equal_power"),
                                  ("op_multiplier_three", "op_three_powers"),
                                  ("op_three_powers", "op_power_square_limit"),
                                  ("op_period_three", "op_square_cycle"),
                                  ("op_third_repeat", "op_period_three"),
                                  ("op_donor_three_dvd", "op_three_split"),
                                  ("op_three_size", "op_donor_three_dvd"),
                                  ("op_three_scan", "op_double_scan"),
                                  ("op_not_three_power", "op_not_equal_power"),
                                  ("op_five_powers", "op_three_powers"),
                                  ("op_lift_complete", "op_lower_root"),
                                  ("op_lift_large", "op_lift_window"),
                                  ("op_lift_range", "op_lower_root"),
                                  ("op_lift_window", "op_lower_test"),
                                  ("op_window_far", "op_lower_miss"),
                                  ("op_lift_step", "op_lift_equal"),
                                  ("op_lift_index", "op_lift_window"),
                                  ("op_index_far", "op_lower_miss"),
                                  ("op_lift_exact", "op_lift_range"),
                                  ("op_lift_product", "op_lift_face"),
                                  ("op_lift_face_exists", "op_lift_product"),
                                  ("op_prime_return", "op_power_class"),
                                  ("op_period_prime_class", "op_five_scan"),
                                  ("op_five_length_cube", "op_period_prime_class"),
                                  ("op_prime_repeat", "op_third_repeat"),
                                  ("op_five_split", "op_three_split"),
                                  ("op_five_scan", "op_three_scan"),
                                  ("op_triple_limit", "op_five_powers"),
                                  ("op_cube_limit", "op_cube_norm"),
                                  ("op_cube_test", "op_cube_far"),
                                  ("op_cube_equal", "op_cube_limit"),
                                  ("op_cube_far", "op_window_far"),
                                  ("op_power_class", "op_cube_test"),
                                  ("op_cube_norm_far", "op_cube_test"),
                                  ("op_cube_obstruction", "op_cube_far"),
                                  ("op_prime_cube_hit", "op_prime_cube_orders"),
                                  ("op_prime_cube_orders", "op_prime_cube_hit"),
                                  ("op_prime_cube_far", "op_cube_obstruction"),
                                  ("op_step_exists", "op_step_ratios"),
                                  ("op_step_ratios", "op_step_exists"),
                                  ("op_row_diamond", "diamond_equal"),
                                  ("op_row_cube", "cube_readings"),
                                  ("op_diamond_scan", "op_prime_cube_far"),
                                  ("op_outer_sum", "op_row_cube"),
                                  ("op_cube_scan", "op_prime_cube_far"),
                                  ("op_scans_far", "op_name_repeat"),
                                  ("op_via_obstruction", "op_via_split"),
                                  ("op_via_split", "op_via_obstruction"),
                                  ("op_via_far", "op_scans_far"),
                                  ("op_donor_ratio", "op_donor_weight"),
                                  ("op_donor_weight", "op_donor_ratio"),
                                  ("op_donor_compare", "op_completion"),
                                  ("op_donor_limit", "op_triple_limit"),
                                  ("op_prime_cubic", "op_class_test"),
                                  ("op_class_pair", "op_cube_limit"),
                                  ("op_class_whole", "op_cube_limit"),
                                  ("op_class_test", "op_cube_test"),
                                  ("op_class_chain", "op_class_whole"),
                                  ("op_class_family", "op_avoid"),
                                  ("op_class_far", "op_cube_far"),
                                  ("op_class_multiple", "op_class_pair"),
                                  ("op_class_forced", "op_power_class"),
                                  ("op_class_conflict", "op_class_far"),
                                  ("op_relative", "op_first_image"),
                                  ("op_least_image", "CountCover"),
                                  ("op_image_far", "CountPrime"),
                                  ("op_image_far", "op_image_prescribe"),
                                  ("op_image_prescribe", "PrimeEquation"),
                                  ("op_image_prescribe", "op_least_image"),
                                  ("op_image_cost", "op_image_prescribe"),
                                  ("op_cycle_back", "op_cycle_cases"),
                                  ("op_cycle_cases", "op_cycle_back"),
                                  ("op_cycle_bound", "op_cycle_cases"),
                                  ("op_column_unique", "CountPrime"),
                                  ("op_gap_generation", "CountCover"),
                                  ("op_gap_column", "count_prime_factor"),
                                  ("op_gap_column", "op_sieve"),
                                  ("op_gap_unbounded", "op_gap_escape"),
                                  ("op_gap_excluded", "op_gap_choice"),
                                  ("op_gap_escape", "op_gap_unbounded"),
                                  ("op_gap_escape", "CountPrime"),
                                  ("op_gap_interval", "op_gap_escape"),
                                  ("op_gap_interval", "CountCover"),
                                  ("op_gap_transfer", "CountPrime"),
                                  ("op_gap_transfer", "op_image_far"),
                                  ("op_donor_length_free", "op_cycle_cases"),
                                  ("op_pure_period", "op_cycle_once"),
                                  ("op_cycle_once", "op_pure_period"),
                                  ("op_cube_donor", "op_cube_two"),
                                  ("op_weight_miss", "op_pure_period"),
                                  ("op_cycle_two", "op_cycle_exact"),
                                  ("op_cube_two", "op_prime_sevenths"),
                                  ("op_face_product", "op_face_realize"),
                                  ("op_face_realize", "op_face_class"),
                                  ("op_face_class", "op_face_realize"),
                                  ("op_face_only", "CountPrime"),
                                  ("op_face_only", "op_gap_column"),
                                  ("op_face_far", "op_face_unbounded"),
                                  ("op_face_unbounded", "op_face_far"),
                                  ("op_face_copies", "op_gap_transfer"),
                                  ("op_face_transfer", "op_gap_escape"),
                                  ("op_weight_scan", "OPCorrection"),
                                  ("op_weight_correction", "op_weight_scan"),
                                  ("op_cycle_weight", "op_cube_two"),
                                  ("op_cube_weight", "op_prime_narrow"),
                                  ("op_exact_length", "op_weight_scan"),
                                  ("op_exact_order", "op_weight_lengths"),
                                  ("op_weight_lengths", "op_cycle_weight"),
                                  ("op_square_excluded", "op_cycle_two"),
                                  ("op_exact_four", "op_prime_narrow"),
                                  ("op_cycle_floor", "op_prime_narrow"),
                                  ("op_prime_narrow", "op_prime_sevenths"),
                                  ("op_off_choice", "CountPrime"),
                                  ("op_off_back", "CountPrime"),
                                  ("op_off_single", "op_off_back"),
                                  ("op_band_all", "op_band_product"),
                                  ("op_band_prime", "op_band_forward"),
                                  ("op_band_value", "CountPrime"),
                                  ("op_band_back", "CountPrime"),
                                  ("op_band_forward", "op_band_back"),
                                  ("op_band_test", "op_band_value"),
                                  ("op_band_transfer", "op_band_unbounded"),
                                  ("op_band_unbounded", "op_band_transfer"),
                                  ("op_pure_length", "op_exact_length"),
                                  ("op_pure_order", "op_exact_order"),
                                  ("op_length_rest", "op_length_pair"),
                                  ("op_length_pair", "op_exact_base"),
                                  ("op_length_repeat", "op_cube_two"),
                                  ("op_idempotent_power", "op_cube_two"),
                                  ("op_idempotent_sum", "op_cube_two"),
                                  ("op_cycle_index", "op_cycle_once"),
                                  ("op_cycle_class", "op_cycle_index"),
                                  ("op_cycle_base", "op_cycle_index"),
                                  ("op_cube_index", "op_projector_split"),
                                  ("op_band_absorb", "op_band_high"),
                                  ("op_band_high", "op_band_absorb"),
                                  ("op_projector_exists", "CountPrime"),
                                  ("op_projector_live", "op_projector_exists"),
                                  ("op_projector_pieces", "op_projector_unit"),
                                  ("op_projector_nonzero", "op_projector_unit"),
                                  ("op_projector_split", "op_projector_unit"),
                                  ("op_projector_unit", "op_projector_nonzero"),
                                  ("op_projector_transfer", "op_projector_unit"),
                                  ("op_projector_small", "op_projector_unit"),
                                  ("op_projector_stable", "op_projector_nonzero"),
                                  ("op_projector_gap", "op_partial"),
                                  ("op_projector_window", "op_projector_end"),
                                  ("op_projector_end", "op_projector_window"),
                                  ("op_projector_unbounded", "op_band_unbounded"),
                                  ("op_projector_fifth", "op_projector_end"),
                                  ("op_repeated_size", "op_root_exhaust"),
                                  ("op_root_remainder", "op_root_finish"),
                                  ("op_root_exhaust", "op_root_band"),
                                  ("op_repeated_return", "op_orbit_match"),
                                  ("op_orbit_match", "op_root_exhaust"),
                                  ("op_orbit_equal", "op_word_match"),
                                  ("op_orbit_bound", "op_repeated_return"),
                                  ("op_orbit_donor", "op_cycle_two"),
                                  ("op_orbit_repeat", "op_cycle_two"),
                                  ("op_cycle_impossible", "op_cycle_cases"),
                                  ("op_no_cycle", "op_cycle_cases"),
                                  ("op_prime_strict", "op_prime_narrow"),
                                  ("op_batch_exists", "CountPrime"),
                                  ("op_batch_include", "op_batch_hit"),
                                  ("op_batch_hit", "op_batch_include"),
                                  ("op_batch_disjoint", "op_projector_high"),
                                  ("op_batch_once", "op_batch_extract"),
                                  ("op_batch_gcd", "op_batch_extract"),
                                  ("op_batch_extract", "op_batch_unit"),
                                  ("op_batch_unit", "op_batch_extract"),
                                  ("op_double_band_exists", "CountPrime"),
                                  ("op_double_band_hit", "op_double_band_keep"),
                                  ("op_double_band_keep", "op_double_band_hit"),
                                  ("op_double_band_unbounded", "op_projector_unbounded"),
                                  ("op_double_band_window", "op_double_band_hit"),
                                  ("op_double_band_separate", "op_double_band_hit"),
                                  ("op_column_return", "CountPrime"),
                                  ("op_column_exists", "CountPrime"),
                                  ("op_first_row_test", "op_large"),
                                  ("op_first_row_unique", "op_first_row_far"),
                                  ("op_first_row_whole", "CountPrime"),
                                  ("op_first_row_faces", "op_first_row_test"),
                                  ("op_first_row_far", "op_first_row_split"),
                                  ("op_first_row_split", "op_first_row_far"),
                                  ("op_first_row_return", "op_first_row_far"),
                                  ("op_off_exact", "CountPrime"),
                                  ("op_off_read", "CountPrime"),
                                  ("op_off_transfer", "CountPrime"),
                                  ("op_off_quadratic", "CountPrime"),
                                  ("op_name_views_down", "op_name_views_up"),
                                  ("op_name_entries", "op_name_local"),
                                  ("op_name_local", "op_name_entries"),
                                  ("op_name_repeat", "op_laws"),
                                  ("op_laws", "op_name_repeat"),
                                  ("op_square_length", "op_power_growth"),
                                  ("op_pure_scan", "op_fourth"),
                                  ("op_power_limit", "op_power_history"),
                                  ("op_power_history", "op_perfect_history"),
                                  ("op_third_sieve", "op_half_column"),
                                  ("op_lower_root", "op_lift_equal"),
                                  ("op_lift_equal", "op_lower_root"),
                                  ("op_lower_test", "op_loose_root"),
                                  ("op_lower_far", "op_lower_miss"),
                                  ("op_lower_miss", "op_lower_far"),
                                  ("op_loose_count", "op_lower_root"),
                                  ("op_gap_sieve", "op_gap_run"),
                                  ("op_half_column", "op_short_window"),
                                  ("op_gap_far", "op_avoid"),
                                  ("op_gap_counter", "op_gap_sieve")):
            scope = scopes[audit.NS + result]
            scope.add(audit.NS + forbidden)
            with self.assertRaisesRegex(ValueError, "Dependent comparison"):
                audit.paths(scopes)
            scope.remove(audit.NS + forbidden)

    def test_closed_witness(self):
        self.assertTrue({audit.ENTRY, audit.FIELD, audit.NS + "polar_recover"} <=
                        set(self.data[audit.MODEL][3]))

    def test_changed_return_equation(self):
        row = self.data[audit.ENTRY]
        self.assertIn("Q k t ↔", row[2])
        row[2] = row[2].replace("Q k t ↔", "Q t k ↔", 1)
        self.rejected("Changed input")

    def test_extra_premise(self):
        self.args[audit.ENTRY].append(["extra", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_changed_support(self):
        self.data[audit.NS + "SameViews"][3].append("And")
        self.rejected("Changed selection dependency")

    def test_model_is_closed(self):
        self.args[audit.MODEL].append(["given", True, "Exists", ["Exists"]])
        self.rejected("Model must be closed")

    def test_missing_theorem(self):
        self.records.pop()
        self.rejected("Duplicate or missing entry")

    def test_new_type_dependency(self):
        self.data[audit.ENTRY][4].append("NewHost.hidden")
        self.rejected("Untraced dependency")

    def test_new_dependency_in_helper(self):
        self.data[audit.NS + "count_common_multiple"][3].append("Nat")
        self.rejected("Additional host declarations")

    def test_recursors_are_counted(self):
        self.groups[0][3] += 1
        self.rejected("Wrong recursor count")

    def test_missing_prime_supplier(self):
        self.data[audit.NS + "op_sieve"][3].append(audit.NS + "absent_proof")
        self.rejected("Missing dependency")


if __name__ == "__main__":
    unittest.main()
