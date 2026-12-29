# Mathematical conjectures

This collection records proofs, counterexamples, and partial investigations of questions from the mathematical literature. Ali Romman created and maintains it.

[All results with PDFs](https://aliromman.com/math) · [@aliromman on X](https://x.com/aliromman)

Ali Romman (2026). *Mathematical conjectures* (v1.1.0). Zenodo. [DOI 10.5281/zenodo.25134469](https://doi.org/10.5281/zenodo.25134469)

The 105 merged results include 103 with Lean proofs and 2 partial investigations. [Source audit](research/audit.md) · [Research ledger](research/ledger.md) · [Publication notes](research/publication.md) · [Verification](#verification)

## Highlights

**[Erdős Problem 708](conjectures/ErdosSuranyi708/README.md).** Ali Romman’s Lean proof establishes $g(n) \le 2n$ for every $n \ge 1$. [PR #120](https://github.com/aliromman/math/pull/120) merged on November 29, 2026. Palomar registered the proof as [PALOMAR-2026-12-24-000090](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000090&version=1). [Terence Tao’s Erdős problems database](https://github.com/teorth/erdosproblems/pull/778) records the Lean proof and lists the problem as `open (Lean)`.

[Paper](https://doi.org/10.5281/zenodo.25175210) · [Write-up](https://aliromman.com/math/erdos-suranyi-708)

## Results

[Additive combinatorics](#additive-combinatorics) · [Algebra and number theory](#algebra-and-number-theory) · [Dice and games](#dice-and-games) · [Euclidean and discrete geometry](#euclidean-and-discrete-geometry) · [Extremal set theory](#extremal-set-theory) · [Graphs and tournaments](#graphs-and-tournaments) · [Matroids, polytopes and posets](#matroids-polytopes-and-posets) · [Probability and stochastic processes](#probability-and-stochastic-processes) · [Trees](#trees) · [Voting and apportionment](#voting-and-apportionment) · [Words and permutations](#words-and-permutations)

### Additive combinatorics

| Title | PR | Status |
| --- | --- | --- |
| [Proof of Ascoli et al.’s Conjecture 1.6 on product-dominant subsets of generalized dihedral groups](conjectures/AscoliDihedralDominance/README.md) | [#52](https://github.com/aliromman/math/pull/52) | Proved |
| [Disproof of Bajnok’s Conjecture 7 on extremizers for restricted sumsets in finite abelian groups](conjectures/BajnokRestrictedInverse/README.md) | [#28](https://github.com/aliromman/math/pull/28) | Disproved |
| [Disproof of Bajnok’s Conjecture 9 on the minimum size of restricted double sumsets in cyclic groups](conjectures/BajnokRestrictedMinimum/README.md) | [#115](https://github.com/aliromman/math/pull/115) | Disproved |
| [Proof of Cilleruelo, Serra and Wötzel’s conjecture on the maximum size of Sidon set systems](conjectures/SidonSetSystems/README.md) | [#61](https://github.com/aliromman/math/pull/61) | Proved |
| [Proof of Conlon, Fox and Pham’s Conjecture 10 on the logarithmic density of monochromatic subset sums](conjectures/CFPLogDensity/README.md) | [#59](https://github.com/aliromman/math/pull/59) | Proved |
| [Proof of Lazarev, Miller and O’Bryant’s Conjecture 8.1 on the first present sum](conjectures/MissingSumFringes/First/README.md) | [#66](https://github.com/aliromman/math/pull/66) | Proved |
| [Proof of Lazarev, Miller and O’Bryant’s Conjecture 8.2 on the start of the longest sumset interval](conjectures/MissingSumFringes/Longest/README.md) | [#67](https://github.com/aliromman/math/pull/67) | Proved |
| [Disproof of the pointwise bound in Sobolewski’s Conjecture 2 on monochromatic progressions in binary pattern sequences](conjectures/SobolewskiPatternBound/README.md) | [#27](https://github.com/aliromman/math/pull/27) | Disproved |
| [Solution to Questions 4.1 and 4.2 of Eliahou, García-García, Marín-Aragón and Vigneron-Tenorio on Buchweitz sets](conjectures/BuchweitzGapset/README.md) | [#24](https://github.com/aliromman/math/pull/24) | Answered |
| [Disproof of Sun’s Conjecture 3.10(ii) on simultaneous distinct differences and products in a circular order](conjectures/SunRealCycles/README.md) | [#19](https://github.com/aliromman/math/pull/19) | Disproved |
| [Disproof of Sun’s Conjecture 3.3(ii) on distinct cyclic differences in finite abelian groups of odd order](conjectures/SunCircularDifferences/README.md) | [#18](https://github.com/aliromman/math/pull/18) | Disproved |

### Algebra and number theory

| Title | PR | Status |
| --- | --- | --- |
| [Proof of Bagchi and Zhou-Zheng’s Conjecture 12 on sporadic shifts without triangular Diophantine pairs](conjectures/TriangularSporadic/README.md) | [#23](https://github.com/aliromman/math/pull/23) | Proved |
| [Disproof of the odd-index case of Chidambaram, Mináč, Nguyen and Tân’s Conjecture 2.11](conjectures/FeketeEquidistribution/README.md) | [#88](https://github.com/aliromman/math/pull/88) | Extension |
| [Proof of Erdős Problem 708](conjectures/ErdosSuranyi708/README.md) | [#120](https://github.com/aliromman/math/pull/120) | Proved |
| [Proof of the Evans–Veselov–Winn Factor 4 Conjecture for Markov polynomials](conjectures/MarkovFactorFour/README.md) | [#85](https://github.com/aliromman/math/pull/85) | Proved |
| [Proof of the Evans–Veselov–Winn Location of 4 conjecture for Markov polynomials](conjectures/MarkovNearestFour/README.md) | [#86](https://github.com/aliromman/math/pull/86) | Proved |
| [Proof of a four-factor family for Gatzweiler and Krattenthaler’s Conjecture 4](conjectures/GatzweilerKrattenthalerShift/README.md) | [#36](https://github.com/aliromman/math/pull/36) | Extension |
| [Proof of Karlovsky’s Conjecture 2 on the sum bound for distinct positive factors](conjectures/KarlovskySumBound/README.md) | [#77](https://github.com/aliromman/math/pull/77) | Proved |
| [Proof of Karlovsky’s Conjecture 3 on attainment of the distinct-factor sum bound](conjectures/KarlovskySumAttainment/README.md) | [#78](https://github.com/aliromman/math/pull/78) | Proved |
| [Disproof of the Lucas-sequence assertion in Sun’s Conjecture 3.1 on successive root ratios](conjectures/SunLucasRatios/README.md) | [#11](https://github.com/aliromman/math/pull/11) | Disproved |
| [Proof of Mabilat’s conjecture on irreducible golden-ratio quiddities](conjectures/MabilatGoldenQuiddities/README.md) | [#38](https://github.com/aliromman/math/pull/38) | Proved |
| [Disproof of Mascia, Rinaldo and Romeo’s Conjecture 1.2 on prime polyomino ideals under the printed zig-zag condition (Z3)](conjectures/PolyominoPrimality/README.md) | [#64](https://github.com/aliromman/math/pull/64) | Disproved |
| [Proof of Somu and Tran’s Conjecture 14 on sums of a practical number and two polygonal numbers](conjectures/PracticalPolygons/README.md) | [#73](https://github.com/aliromman/math/pull/73) | Proved |
| [Disproof of the exponent-1/2000 case of Sun’s Conjecture 2.1](conjectures/SunPrimePowers/README.md) | [#16](https://github.com/aliromman/math/pull/16) | Extension |
| [Solution to Tan, Wu and Hon’s Problem 1 on the periodicity threshold for partitions avoiding a prescribed sum](conjectures/TanWuHon/README.md) | [#71](https://github.com/aliromman/math/pull/71) | Answered |
| [Proof of Tengely and Ulas’s Conjecture 4.6 on equal values of restricted partition functions](conjectures/TengelyPartition/README.md) | [#97](https://github.com/aliromman/math/pull/97) | Proved |
| [Proof of Ulas’s Conjecture 4.4 on real zeros of Stern polynomials](conjectures/UlasStern/README.md) | [#70](https://github.com/aliromman/math/pull/70) | Proved |

### Dice and games

| Title | PR | Status |
| --- | --- | --- |
| [Solution to Beideman, Bowen and Müyesser’s Question 3 on selective compounds](conjectures/SelectiveCompound/README.md) | [#50](https://github.com/aliromman/math/pull/50) | Answered |
| [Solution to Bellec and Fritz’s attainment question for the Beat the Average game](conjectures/BellecFritzDice/README.md) | [#90](https://github.com/aliromman/math/pull/90) | Answered |
| [Proof of Conjecture 1.11 on the mean length of the accelerated Zeckendorf game](conjectures/AcceleratedZeckendorf/README.md) | [#92](https://github.com/aliromman/math/pull/92) | Proved |
| [Disproof of Drexel, Peng and Richey’s Conjecture 1 on bias monotonicity in Penney’s ante](conjectures/PenneyBias/README.md) | [#74](https://github.com/aliromman/math/pull/74) | Disproved |
| [Proof of Gallian and Rusin’s conjecture on the maximum game-size of 30-sided dice](conjectures/GallianRusinGame/README.md) | [#63](https://github.com/aliromman/math/pull/63) | Proved |
| [Proof of Gallian and Rusin’s conjecture on 105-sided solution dice](conjectures/GallianRusinDice/README.md) | [#62](https://github.com/aliromman/math/pull/62) | Proved |
| [Proof of Gallian and Rusin’s conjecture on solution dice with p²q faces](conjectures/GallianRusinPrimeSquare/README.md) | [#65](https://github.com/aliromman/math/pull/65) | Proved |
| [Disproof of Hur and Kim’s fair dice conjecture (Conjecture 1)](conjectures/HurKimFairDice/README.md) | [#32](https://github.com/aliromman/math/pull/32) | Disproved |

### Euclidean and discrete geometry

| Title | PR | Status |
| --- | --- | --- |
| [Disproof of Aichholzer et al.’s wheel-set conjecture for perfect matchings with prescribed crossings](conjectures/WheelMatchings/README.md) | [#68](https://github.com/aliromman/math/pull/68) | Disproved |
| [Solution to the Barequet–Madras–Peters problem on nonsquare minimum-area totally concave polyominoes](conjectures/BarequetRectangularPolyomino/README.md) | [#47](https://github.com/aliromman/math/pull/47) | Answered |
| [Proof of Edelsbrunner, Garber and Saghafian’s Conjecture C on maximal planar hypertriangulations](conjectures/Hypertriangulations/README.md) | [#87](https://github.com/aliromman/math/pull/87) | Proved |
| [Solution to Erdős–Purdy–Straus Problem 3.4 on the sharp area ratio for a largest inscribed triangle with a boundary side](conjectures/ErdosPurdyStraus/README.md) | [#81](https://github.com/aliromman/math/pull/81) | Answered |
| [Disproof of Liu’s Conjecture 1 on the median refinement of the Erdős–Mordell inequality](conjectures/LiuMedianRatio/README.md) | [#15](https://github.com/aliromman/math/pull/15) | Disproved |
| [Proof of Liu’s Conjecture 1 on Walker’s inequality with side-power weights](conjectures/LiuWalkerOne/README.md) | [#2](https://github.com/aliromman/math/pull/2) | Proved |
| [Proof of Liu’s Conjecture 2 on Walker’s inequality with side-sum weights](conjectures/LiuWalkerTwo/README.md) | [#3](https://github.com/aliromman/math/pull/3) | Proved |
| [Proof of Liu’s Conjecture 3 on Walker’s inequality with triangle-excess weights](conjectures/LiuWalkerThree/README.md) | [#4](https://github.com/aliromman/math/pull/4) | Proved |
| [Disproof of Liu’s Conjecture 6.4 on weighted Erdős–Mordell bounds for an interior point](conjectures/LiuWeightedRadicals/README.md) | [#14](https://github.com/aliromman/math/pull/14) | Disproved |
| [Proof of Palsson and Yu’s Conjecture 10 on planar point sets with four triangle congruence classes](conjectures/PalssonYuTriangles/README.md) | [#41](https://github.com/aliromman/math/pull/41) | Proved |
| [Obstructions to 33-point extensions of specified order types in Erdős Problem 107](conjectures/ErdosSzekeres/README.md) | [#9](https://github.com/aliromman/math/pull/9) | Partial |
| [Proof of the sharp lattice-square ratio in Bárány and Füredi’s covering-radius conjecture](conjectures/BaranyFurediCover/README.md) | [#48](https://github.com/aliromman/math/pull/48) | Extension |
| [Disproof of the quadrilateral case of Straus’s Conjecture 1](conjectures/StrausBoundaryPolygon/README.md) | [#75](https://github.com/aliromman/math/pull/75) | Extension |

### Extremal set theory

| Title | PR | Status |
| --- | --- | --- |
| [Proof of Borg’s Conjecture 1.4 on intersecting systems of signed sets](conjectures/BorgSignedSets/README.md) | [#116](https://github.com/aliromman/math/pull/116) | Proved |

### Graphs and tournaments

| Title | PR | Status |
| --- | --- | --- |
| [Proof of Alikhani’s Conjecture 5 on the minimum degree and the number of distinct edge-cover roots](conjectures/EdgeCoverRootCount/README.md) | [#20](https://github.com/aliromman/math/pull/20) | Proved |
| [Proof of Brown and Cameron’s Conjecture 4.2 on the maximum modulus of independence roots of graphs](conjectures/BrownCameronGraphModulus/README.md) | [#29](https://github.com/aliromman/math/pull/29) | Proved |
| [Disproof of Brown and Mol’s conjecture on uniqueness of node-reliability fixed points in graphs with two or more cut vertices](conjectures/BrownMolFixed/README.md) | [#101](https://github.com/aliromman/math/pull/101) | Disproved |
| [Solution to George’s problem on the rational degree roots of graphs of a given order](conjectures/GeorgeRationalDegreeRoots/README.md) | [#12](https://github.com/aliromman/math/pull/12) | Answered |
| [Solution to Haslegrave’s Question 1 on difference and sum indices of bipartite graphs](conjectures/HaslegraveBipartite/README.md) | [#53](https://github.com/aliromman/math/pull/53) | Answered |
| [Solution to Haslegrave’s Question 3 on exclusive sum numbers and bounded sum index](conjectures/ExclusiveSumBound/README.md) | [#56](https://github.com/aliromman/math/pull/56) | Answered |
| [Disproof of Leander and Linusson’s Conjecture 2 on path correlation in randomly oriented fixed-edge graphs](conjectures/LeanderLinusson/README.md) | [#94](https://github.com/aliromman/math/pull/94) | Disproved |
| [Disproof of Li’s Odd Biconnected Graphs Conjecture on sandpile identities](conjectures/GaoLiSandpile/README.md) | [#39](https://github.com/aliromman/math/pull/39) | Disproved |
| [Disproof of Ma and Tang’s Conjecture 5.2 on even-cycle homomorphism densities in tournaments](conjectures/MaTangCarousel/README.md) | [#89](https://github.com/aliromman/math/pull/89) | Disproved |
| [Proof of Pirzada, Naikoo and Chishti’s Conjecture 2.1 on bipartite score sets](conjectures/BipartiteScoreSets/README.md) | [#60](https://github.com/aliromman/math/pull/60) | Proved |
| [Disproof of Savchenko’s conjecture on minimum cycle counts in tournaments of bounded diameter](conjectures/SavchenkoDiameter/README.md) | [#91](https://github.com/aliromman/math/pull/91) | Disproved |
| [Proof of Savchenko’s conjecture on the minimum number of directed six-cycles in a regular tournament](conjectures/SavchenkoSix/README.md) | [#95](https://github.com/aliromman/math/pull/95) | Proved |
| [Proof of Yang, Yerger and Zhou’s Conjecture 2 on pebbling weights for pendant hypercubes](conjectures/YangYergerZhouCube/README.md) | [#57](https://github.com/aliromman/math/pull/57) | Proved |

### Matroids, polytopes and posets

| Title | PR | Status |
| --- | --- | --- |
| [Disproof of Defant and Lin’s Conjecture 10.2 on down-degree homometry in ν-Tamari lattices](conjectures/DefantLinHomometry/README.md) | [#54](https://github.com/aliromman/math/pull/54) | Disproved |
| [Disproof of Elizalde et al.’s Conjecture 5.4(b) on order-ideal sizes under fence rowmotion](conjectures/FenceRowmotion/README.md) | [#51](https://github.com/aliromman/math/pull/51) | Disproved |
| [Solution to Faustini and Vargas’s Problem 6.7 on flag vectors of connected split matroids](conjectures/SplitMatroidFlags/README.md) | [#40](https://github.com/aliromman/math/pull/40) | Answered |
| [Solution to Ferroni and Schröter’s Problem 3.5 on the initial entries of matroid base polytope f-vectors](conjectures/FerroniFacePrefix/README.md) | [#30](https://github.com/aliromman/math/pull/30) | Answered |
| [Disproof of real-rootedness for Narayana sums of generalized permutohedra in Defant’s Question 6.1](conjectures/DefantNarayana/README.md) | [#22](https://github.com/aliromman/math/pull/22) | Answered |
| [Proof of Kölbl’s Conjecture 3 on canonical-line Ehrhart roots of reflexive polytopes with unimodal numerators](conjectures/KolblSimplexRoots/README.md) | [#21](https://github.com/aliromman/math/pull/21) | Proved |
| [Formalization of Mantra Patel’s 13-gon counterexample to Lundström and Saud Maia Leite’s Question 6.4](conjectures/PolygonEhrhart/README.md) | [#93](https://github.com/aliromman/math/pull/93) | Formalization |
| [Disproof of Olarte, Santos, Spreer and Stump’s Conjecture 3.5 on dual pairs in flag complexes](conjectures/OlarteSantosSpreerStump/README.md) | [#114](https://github.com/aliromman/math/pull/114) | Disproved |

### Probability and stochastic processes

| Title | PR | Status |
| --- | --- | --- |
| [Disproof of Berend, Ernst, Kontorovich and Kumar’s Conjecture 5.2 on optimal bases for k-wise independent bits](conjectures/BekkOrder/README.md) | [#96](https://github.com/aliromman/math/pull/96) | Disproved |
| [Disproof of Campbell’s coupon-collection conjecture](conjectures/CampbellCoupons/README.md) | [#82](https://github.com/aliromman/math/pull/82) | Disproved |
| [Proof of a corrected form of Aldous and Fill’s Example 7.22 on cyclic adjacent transpositions](conjectures/AldousFillAdjacent/README.md) | [#102](https://github.com/aliromman/math/pull/102) | Correction |
| [Proof of positive recurrence and the stationary tail exponent for Matrix event-graph width](conjectures/MatrixWidth/README.md) | [#99](https://github.com/aliromman/math/pull/99) | Proved |
| [Proof of Khovanova and Wang’s Conjecture 7.1 on uniform final shadows in two-sided chip dispersion](conjectures/ChipShadow/README.md) | [#100](https://github.com/aliromman/math/pull/100) | Proved |
| [Proof of the Nagaev–Chebotarev conjecture on the exact binomial–Poisson distance at mean one](conjectures/PoissonApproximation/README.md) | [#79](https://github.com/aliromman/math/pull/79) | Proved |
| [Disproof of Weinberger and Shayevitz’s Conjecture 1 on greedy dictatorship for the binary erasure channel](conjectures/WeinbergerShayevitz/README.md) | [#98](https://github.com/aliromman/math/pull/98) | Disproved |

### Trees

| Title | PR | Status |
| --- | --- | --- |
| [Disproof of the Aliste-Prieto–de Mier–Zamora conjecture on the smallest trees with the same restricted U-polynomial](conjectures/RestrictedUMinimum/README.md) | [#7](https://github.com/aliromman/math/pull/7) | Disproved |
| [Disproof of the Brosch–Puges double-caterpillar conjecture on tree profiles (Conjecture 1)](conjectures/BroschPugesTreeProfile/README.md) | [#34](https://github.com/aliromman/math/pull/34) | Disproved |
| [Proof of Brown and Cameron’s Conjecture 4.4 on the maximum modulus of independence roots of even-order trees](conjectures/BrownCameronEvenTrees/README.md) | [#25](https://github.com/aliromman/math/pull/25) | Proved |
| [Proof of Chauve, Ponty and Wallner’s Conjecture 4.5 on extremal duplication–loss histories](conjectures/ChauveHistoryGrowth/README.md) | [#43](https://github.com/aliromman/math/pull/43) | Proved |
| [Proof of an arbitrary eternal-domination gap for Clow and van Bommel’s Conjecture 8.2](conjectures/EternalTreeDomination/README.md) | [#83](https://github.com/aliromman/math/pull/83) | Extension |
| [Disproof of Dossou-Olory and Wagner’s conjecture on four-branch extremizers for the inducibility of the five-leaf tree A₅](conjectures/WagnerTreeInducibility/README.md) | [#31](https://github.com/aliromman/math/pull/31) | Disproved |
| [Disproof of the Engbers–Erey conjecture on maximum average maximal-matching size in trees of fixed order and diameter](conjectures/EngbersErey/README.md) | [#1](https://github.com/aliromman/math/pull/1) | Disproved |
| [Proof of George’s Conjecture 1 on nonreal degree roots of trees in the unit disk](conjectures/GeorgeTreeDegreeRoots/README.md) | [#10](https://github.com/aliromman/math/pull/10) | Proved |
| [Two-site branch exchanges and a finite three-site search in Stanley’s tree isomorphism question](conjectures/StanleyTreeCSF/README.md) | [#6](https://github.com/aliromman/math/pull/6) | Partial |
| [Proof of the leaf-extension theorem for Wang’s local-density maximizers](conjectures/WangLocalDensity/README.md) | [#76](https://github.com/aliromman/math/pull/76) | Proved |

### Voting and apportionment

| Title | PR | Status |
| --- | --- | --- |
| [Proof of Janson and Linusson’s conjecture on the probability of the Alabama paradox under Hamilton’s method](conjectures/AlabamaParadox/README.md) | [#33](https://github.com/aliromman/math/pull/33) | Proved |
| [Proof of Kurz and Napel’s conjecture on a voter with half the Banzhaf power of each other voter](conjectures/KurzBanzhaf/README.md) | [#55](https://github.com/aliromman/math/pull/55) | Proved |
| [Proof of Kurz’s Conjecture 8 on Banzhaf approximation in weighted voting games](conjectures/KurzWeighted/README.md) | [#58](https://github.com/aliromman/math/pull/58) | Proved |
| [Disproof of McCune’s Conjecture 1 on Alabama-paradox probabilities](conjectures/McCuneSeatJumps/README.md) | [#37](https://github.com/aliromman/math/pull/37) | Disproved |

### Words and permutations

| Title | PR | Status |
| --- | --- | --- |
| [Proof of Archer et al.’s conjecture on cycles avoiding 3412 in one-line form and 213 in cycle form](conjectures/ArcherCycles/README.md) | [#46](https://github.com/aliromman/math/pull/46) | Proved |
| [Proof of Bevan and Threlfall’s Conjecture 21 on consecutive patterns between inversion thresholds](conjectures/ConsecutiveThreshold/README.md) | [#72](https://github.com/aliromman/math/pull/72) | Proved |
| [Disproof of Bevan and Threlfall’s Conjecture 22 on unimodality of consecutive pattern counts](conjectures/ConsecutivePatternValley/README.md) | [#69](https://github.com/aliromman/math/pull/69) | Disproved |
| [Proof of the Burstein–Hästö–Mansour conjecture on the packing density of the vincular pattern 12-1](conjectures/WordPacking121/README.md) | [#13](https://github.com/aliromman/math/pull/13) | Proved |
| [Proof of Butler, Hadaway, Lenius, Martens and Moats’s Conjecture 13 on lucky spots in parking functions](conjectures/LuckySpots/README.md) | [#80](https://github.com/aliromman/math/pull/80) | Proved |
| [Proof of Billey, Fahrbach and Talmage’s Conjecture 6.4 on the complex zeros of peak polynomials](conjectures/PeakRootBounds/README.md) | [#117](https://github.com/aliromman/math/pull/117) | Proved |
| [Proof of Billey, Fahrbach and Talmage’s Conjecture 6.5 on real-rooted peak polynomials](conjectures/BilleyFahrbachTalmageClassification/README.md) | [#118](https://github.com/aliromman/math/pull/118) | Proved |
| [Proof of Černý’s Conjecture 34 on counting fair words](conjectures/CernyFairWords/README.md) | [#35](https://github.com/aliromman/math/pull/35) | Proved |
| [Disproof of Fang’s Conjecture 5.7 on the length of a most frequent subsequence](conjectures/FangSubwordLength/README.md) | [#42](https://github.com/aliromman/math/pull/42) | Disproved |
| [Disproof of the finite layered-maximizer assertion in Burstein, Hästö and Mansour’s Conjecture 2.8](conjectures/LayeredWordPacking/README.md) | [#17](https://github.com/aliromman/math/pull/17) | Disproved |
| [Disproof of Hwang’s conjecture on adding cells to a triangular permutation board](conjectures/HwangPermanent/README.md) | [#44](https://github.com/aliromman/math/pull/44) | Disproved |
| [Four-letter counterexamples to Brauner et al.’s Conjecture 4.1 on balanced words](conjectures/BraunerBalancedWords/README.md) | [#49](https://github.com/aliromman/math/pull/49) | Extension |
| [Solution to Larson’s Question 2 on optimal power maps of symmetric groups](conjectures/LarsonPowerMap/README.md) | [#45](https://github.com/aliromman/math/pull/45) | Answered |
| [Disproof of Presutti and Stromquist’s Conjecture 10.1 on the proposed packing-density optimizer for 2413](conjectures/PresuttiStromquist/README.md) | [#84](https://github.com/aliromman/math/pull/84) | Disproved |

## Verification

Neither partial result has a Lean proof. For [Erdős Problem 107](conjectures/ErdosSzekeres/README.md), Lean defines the problem and the proposed bound. A geometric argument reduces the restricted cases to SAT, and CaDiCaL checks those cases. For [Stanley’s tree question](conjectures/StanleyTreeCSF/README.md), a written proof covers two attachment sites. A separate Python search tests a finite family with three sites.

### Full verification

Run these commands from the root of a clean checkout with Elan installed. [Elan installation][elan]

For a downloaded source ZIP, unpack it first. In the extracted project directory, run `git init -q` and `git add .` so the verifier can check the tracked Lean files.

```sh
lake exe cache get
python3 scripts/verify.py
python3 scripts/test_verify.py
python3 scripts/test_selection.py
```

The first command downloads cached build files for the pinned Mathlib release. The verifier builds the Lean library with warnings as errors and runs the pinned `leanchecker` executable on the selected modules, including their private proof bodies. The verifier checks that every expected object file exists and that the checker reports each selected module. It also traces the axiom dependencies of every local declaration. The last two commands test proof rejection and change selection.

### Scoped pull request checks

On pull requests, CI compares the tested merge commit with its first parent. It rebuilds changed research modules and their transitive importers, replays their proofs, and checks the full axiom contract in each affected directory. Edits to documentation alone pass after the verifier checks whether research sources use the changed files. Changes to the toolchain, dependencies, or verifier require a full check. Select **Run workflow** in the Lean workflow to audit the entire revision. To reproduce a pull request check locally, run `python3 scripts/verify.py --base BASE --fetch-cache`, where `BASE` is the tested base commit.

Each research directory with Lean sources has an `axioms` file. Each result entry gives the qualified theorem name and its exact transitive axioms. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The marker `statement` registers the Lean definition of an open question.

© 2026 Ali Romman · [Apache License 2.0](LICENSE) · [Cite this project](CITATION.cff) · [All pull requests][pulls]

[elan]: https://github.com/leanprover/elan
[pulls]: https://github.com/aliromman/math/pulls?q=is%3Apr+sort%3Acreated-desc
