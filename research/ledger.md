# Research ledger

The catalogue contains **104 merged mathematical notes**. Counting one primary
source target per note gives **47 conjectures proved and 41 disproved**. Another
13 notes answer other published questions or problems, one corrects a heuristic,
and two report partial investigations. In total, 102 notes contain a Lean proof
of the reported result. These are counts of mathematical coverage. The number
of worldwide first resolutions remains undetermined. [Result catalogue](../README.md#results) · [Source audit for all 104 notes](audit.md)

## Publication audit

| Primary source target | In the four research registers | Outside the registers | All merged notes |
| --- | ---: | ---: | ---: |
| Conjecture proved | 44 | 3 | 47 |
| Conjecture disproved | 37 | 4 | 41 |
| Other question or problem answered | 13 | 0 | 13 |
| Heuristic corrected | 1 | 0 | 1 |
| Partial investigation | 0 | 2 | 2 |
| **Total** | **95** | **9** | **104** |

The 13 other answers are PRs 12, 22, 24, 30, 40, 45, 47, 50, 53, 56, 81, 90 and 93. PR 102 corrects the Aldous–Fill hitting-time heuristic. PRs 6 and 9 are the two partial investigations. The [source audit](audit.md) identifies the primary target and finding for each PR.

The first three campaign registers contain 90 entries. The fourth adds five.
PRs 1–4, 6, 7, 9, 36 and 48 account for the other nine. The two partials
concern Stanley’s tree question and the convex-heptagon threshold. PRs 36,
48 and 49 are included among the 41 disproofs because their statements
contradict distinct source conjectures. The earlier ledger listed those three
extensions separately. Its original 80-conjecture subtotal becomes **85** after
the five merges, or **86** if it includes the separate finiteness prediction in
PR 49. Counting all three extension targets gives **88**. Each convention
counts a primary source target once. [Original classification](#what-the-99-mathematical-prs-settled) · [Partial results and extensions](#partial-results-and-extensions)

The Open Problems Catalog and Mantra Patel had already given the 13-gon answer
formalized in PR 93. The hexagon of Fleischer and coauthors already refuted
the triangle case behind PR 75 in 1992. The new nonagon handles the quadrilateral
case. In PR 99 the authors’ drift estimate and Foster’s criterion give positive
recurrence, while the exact stationary tail exponent is an additional result.
The audit records which parts of each note use known proofs, constructions or
counts. [13-gon](../conjectures/PolygonEhrhart/README.md) · [Quadrilateral](../conjectures/StrausBoundaryPolygon/README.md) · [Matrix event graph](../conjectures/MatrixWidth/README.md)

The five later drafts merged after separate reviews and protected checks on
successive merge candidates. Their sources, provenance and distinct theorem
statements remain in their historical PRs. [#114 verification](https://github.com/aliromman/math/actions/runs/46180155240/job/141087669559) · [#115](https://github.com/aliromman/math/actions/runs/46180383128/job/141088369677) · [#116](https://github.com/aliromman/math/actions/runs/46180529531/job/141088826340) · [#117](https://github.com/aliromman/math/actions/runs/46180774365/job/141089573234) · [#118](https://github.com/aliromman/math/actions/runs/46181001092/job/141090279079)

PR 120 is an open draft independent of these 104 entries. Its first verified revision proves the sharp
asymptotic upper bound for Erdős Problem 708. A separate review branch formalizes
the matching historical lower bound and the limit for the least universal budget.
The original asymptotic research session ran for
3 h 48 min, with 3,900,000 uncached input tokens, 305,730,000 cached input
tokens and 1,720,000 output tokens including reasoning. The present review of
the lower bound belongs to publication maintenance. [Original asymptotic check](https://github.com/aliromman/math/actions/runs/46065363469/job/140729250564) · [Asymptotic research accounting](https://github.com/aliromman/math/blob/6696e099365f72e693821a7ae78b6f8ad3a16f1d/research/ledger.md#numbered-erd%C5%91s-problem-27-november-2026) · [Historical construction and limit](https://github.com/aliromman/math/blob/6696e099365f72e693821a7ae78b6f8ad3a16f1d/conjectures/ErdosSuranyi708/README.md)

The later pointwise draft claims the bound for every positive input size. Its final hosted check passed at 22:17 UTC on 28 November. It remains open for a separate maintainer review and contributes no entry to the 104 merged notes. [Checked pointwise argument](https://github.com/aliromman/math/blob/9ec7fe9391540c1053b5bc7b29a27b1e6fd99616/conjectures/ErdosSuranyi708/PointwiseArgument.md) · [Hosted check](https://github.com/aliromman/math/actions/runs/46194835245/job/141133571633) · [PR and final research accounting](https://github.com/aliromman/math/pull/120)

### Final verification and cumulative measured work

The final mathematical revision is [commit 9278a806b3](https://github.com/aliromman/math/commit/9278a806b3dbd5e04b99cd003252d515b506a7af). GitHub Actions built this commit from a clean checkout. A separate clean local build used [the identical Lean sources and verifier](https://github.com/aliromman/math/tree/d53df9f03b480b7c543e33337f47080985468048). Both sites replayed all **686 research modules** and checked **15,307 local declarations**. The 104 contract files specify **289 exact transitive axiom lists**. The toolchain was Lean 4.36.0 at both sites. The cutoff is the completed hosted audit on 28 November 2026 at 23:01 UTC. [Full verification log](https://github.com/aliromman/math/actions/runs/46194258212/job/141131792097)

| Recorded work | Working wall time | Uncached input | Cached input | Output | Total excluding cache | Total including cache |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Four research campaigns and earlier repository maintenance | 21 h 32 min | 23,380,000 | 2,134,440,000 | 7,390,000 | 30,770,000 | 2,165,210,000 |
| Separate Erdős–Surányi asymptotic research | 3 h 48 min | 3,900,000 | 305,730,000 | 1,720,000 | 5,630,000 | 311,360,000 |
| Publication review and verification | 3 h 51 min | 2,390,000 | 154,830,000 | 480,000 | 2,870,000 | 157,700,000 |
| Automated approval checks for the three rows above | Included above | 10,960,000 | 106,260,000 | 110,000 | 11,060,000 | 117,320,000 |
| **Subtotal through the collection audit** | 29 h 10 min | 40,630,000 | 2,701,260,000 | 9,700,000 | 50,330,000 | 2,751,590,000 |
| Pointwise work reported in open PR 120 | 4 h 37 min | 3,530,000 | 341,100,000 | 1,710,000 | 5,240,000 | 346,340,000 |
| **All recorded work, including the open draft** | 30 h 41 min | 44,160,000 | 3,042,360,000 | 11,400,000 | 55,570,000 | 3,097,930,000 |

Working time is the union of the recorded intervals. The final row counts the 3 h 07 min shared by the pointwise research and the collection review once. The publication review includes the maintainer and three reviewers, the historical lower-bound formalization, and waits for protected checks.

The first three rows count the researchers and mathematical reviewers. The fourth row adds 1,182 separately metered automated approval calls from the same periods, including 189 during this review. We matched each call to its participant and time interval. The historical tables below retain the original research-team figures.

The separate asymptotic research ends at its hosted check on 27 November. The pointwise row uses that team's two reported periods through 22:17 UTC on 28 November and includes its three metered approval reviewers. Output includes reasoning. Each total is rounded from unrounded values. Early work on PRs 1–9 has no comparable usage record. [Pointwise accounting](https://github.com/aliromman/math/pull/120)

## Research after v1.0.0

The next campaign began on 27 November 2026 at 05:44 UTC. Its first verified
draft disproves Olarte, Santos, Spreer and Stump’s Conjecture 3.5 on dual
pairs in flag complexes. The 12-vertex example has nine essential vertices.
An independent reviewer checked the published statement and enumerated all
4,096 subsets. CI rebuilt and replayed both Lean modules and checked both
axiom contracts. [Draft PR 114](https://github.com/aliromman/math/pull/114) ·
[Proof verification](https://github.com/aliromman/math/actions/runs/45951794370)

The second draft disproves Bajnok’s Conjecture 9 on restricted double
sumsets. A set of 19 residues modulo 444 has 34 sums of distinct pairs.
The conjecture predicts 35. An independent reviewer checked the published
formula and the example. CI built and replayed four Lean modules and
checked five axiom contracts. [Draft PR 115](https://github.com/aliromman/math/pull/115) ·
[Proof verification](https://github.com/aliromman/math/actions/runs/45959191164)

The third draft proves both clauses of Borg’s Conjecture 1.4 on signed
sets. Borg’s weighted reduction and the theorem of Chang, Liu and Liu already
imply the maximum size. The new result identifies exactly when a nonstar
family can attain that size. Independent review checked the equality cases
and enumerated 33,021 small instances. CI built and replayed 13 Lean modules
and checked both axiom contracts. [Draft PR 116](https://github.com/aliromman/math/pull/116) ·
[Proof verification](https://github.com/aliromman/math/actions/runs/45962046706)

The fourth draft proves both bounds on the complex zeros of peak polynomials
in Billey, Fahrbach and Talmage’s Conjecture 6.4. The disk bound follows
from Alex Chengyu Li’s coefficient theorem. The real-part bound follows by
induction on the gaps between peaks. An independent reviewer checked the
formal statement and compared the estimates with exact permutation counts
for 10,945 peak sets. CI built and replayed 18 modules, checked 847 local
declarations and enforced four exact axiom expectations. [Draft PR 117](https://github.com/aliromman/math/pull/117) ·
[Proof verification](https://github.com/aliromman/math/actions/runs/45972506522)

The final proof revision shares the evaluation and growth lemmas with the
real-root classification. CI replayed all 19 modules and checked the same
847 declarations and four axiom expectations. [Final proof verification](https://github.com/aliromman/math/actions/runs/45974220479)

The fifth draft proves Billey, Fahrbach and Talmage’s Conjecture 6.5. The
original authors proved that six families of peak sets give polynomials whose
roots are all integers. The new proof shows that the polynomial of every
other nonempty peak set has a nonreal root. Two independent reviews checked
the argument and its translation from permutation counts. Exact Sturm chains
confirmed the classification for all 10,945 nonempty peak sets with last peak
at most 20. Of these, 3,573 had only real roots. A clean local build and
GitHub CI each replayed all 47 affected modules, checked 1,400 local
declarations and confirmed six exact axiom expectations for proof revision
`83f199675d6173119316c8e303edc1d98f98046a`.
[Original conjecture](https://arxiv.org/html/1410.8506v2#S6) · [Draft PR 118](https://github.com/aliromman/math/pull/118) · [Final campaign proof verification](https://github.com/aliromman/math/actions/runs/45976292032/job/140428729395)

| Cutoff (UTC) | Verified resolutions | Numbered Erdős problems | Elapsed | Uncached input | Cached input | Output | Total excluding cache | Total including cache |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 27 November 2026, 06:28 | 1 | 0 | 44 min | 880,000 | 51,940,000 | 270,000 | 1,150,000 | 53,090,000 |
| 27 November 2026, 07:34 | 2 | 0 | 1 h 50 min | 1,660,000 | 172,790,000 | 690,000 | 2,340,000 | 175,130,000 |
| 27 November 2026, 07:59 | 3 | 0 | 2 h 15 min | 2,160,000 | 216,990,000 | 830,000 | 2,990,000 | 219,980,000 |
| 27 November 2026, 09:19 | 4 | 0 | 3 h 36 min | 3,590,000 | 344,090,000 | 1,320,000 | 4,910,000 | 349,000,000 |
| 27 November 2026, 09:48 | 5 | 0 | 4 h 05 min | 3,960,000 | 393,170,000 | 1,450,000 | 5,410,000 | 398,580,000 |

The campaign has verified all five target resolutions. None has a numbered
Erdős problem ID. The five drafts add 75 distinct Lean modules. Drafts 117
and 118 share ten identical modules. Each row gives cumulative figures
through the corresponding proof check, including concurrent investigations.
Each total counts each participant once and is rounded independently. The 99
mathematical PRs catalogued at v1.0.0 predate these drafts.

The research total adds the unrounded records for the four campaigns with
comparable usage counters. The second row also includes the recorded review
and merging work through the v1.0.0 collection audit. Usage for PRs 1–9 is
unavailable.

| Recorded work through the final proof check | Working wall time | Uncached input | Cached input | Output | Total excluding cache | Total including cache |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Four research campaigns | 14 h 54 min | 20,560,000 | 1,811,120,000 | 6,520,000 | 27,080,000 | 1,838,200,000 |
| Research and recorded repository maintenance | 21 h 32 min | 23,380,000 | 2,134,440,000 | 7,390,000 | 30,770,000 | 2,165,210,000 |

The investigation of Billey, Fahrbach and Talmage’s separate last-real-root
conjecture recovered a previous proof. Work on the Erdős–Nešetřil question
about monochromatic triangles reached a graph decomposition whose required
structural theorem remains unformalized here. Both investigations are outside
the five.
[Separate last-real-root proof](https://github.com/Aurantium-47/peak-polynomial-last-real-root) · [Erdős, Problem 8](https://www.renyi.hu/~p_erdos/1984-11.pdf#page=7)

## What the 99 mathematical PRs settled

At the v1.0.0 cutoff, counting one primary target per PR and listing the three catalogue extensions
separately gives **80 distinct conjectures settled, 44 proved and 36
disproved**. Another 13 PRs answer published questions or problems. One
corrects a heuristic. The 97 Lean-verified result notes include the three
extensions. The other two notes report partial investigations.

| Primary contribution | Before the campaigns | First | Second | Third | All PRs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Conjecture proved | 3 | 2 | 26 | 13 | 44 |
| Conjecture disproved | 2 | 7 | 14 | 13 | 36 |
| Other published question or problem answered | 0 | 1 | 9 | 3 | 13 |
| Published heuristic corrected | 0 | 0 | 0 | 1 | 1 |
| Extension of an earlier counterexample | 0 | 0 | 3 | 0 | 3 |
| Partial investigation | 2 | 0 | 0 | 0 | 2 |
| **Mathematical PRs** | **7** | **10** | **52** | **30** | **99** |
| **Of these, in the historical registers** | **0** | **10** | **50** | **30** | **90** |

The nine outside the registers are five earlier resolutions (PRs 1–4 and 7),
two partial investigations (6 and 9), and two extensions (36 and 48).
The 90 registered entries comprise 75 primary conjectures, 13 other question
or problem entries, the balanced-word extension (49), and the correction to
the Aldous–Fill hitting-time heuristic in Example 7.22 (102).
[Aldous and Fill, Example 7.22](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch7.S2.html)

The 13 question or problem entries are PRs 12, 22, 24, 30, 40, 45, 47, 50,
53, 56, 81, 90, and 93. For example, PR 81 determines the sharp area ratio
asked for in Erdős–Purdy–Straus Problem 3.4. PR 71 counts among the 44
proofs because Tan, Wu and Hon explicitly conjectured the order of the
periodicity threshold in Problem 1. [Erdős, Purdy and Straus, p. 52](https://users.renyi.hu/~p_erdos/1982-09.pdf#page=8)
· [Tan, Wu and Hon, §5, p. 1403](https://doi.org/10.1016/j.disc.2016.09.034)

### Partial results and extensions

| PR | Status | What the work establishes |
| --- | --- | --- |
| [6](../conjectures/StanleyTreeCSF/README.md) | Partial | A two-site branch-exchange argument and a search of 111,144 trees in a three-site family. Stanley’s question for all trees remains open. |
| [9](../conjectures/ErdosSzekeres/README.md) | Partial | No 33-point set in general position without a convex heptagon can contain the order type of one specified 27-point set or of any of the 496 two-point deletions of the classical 32-point construction. The general 33-point question remains open. |
| [36](../conjectures/GatzweilerKrattenthalerShift/README.md) | Extension | CoPEER had already disproved Gatzweiler–Krattenthaler Conjecture 4. This PR gives an infinite family using four factors. [Earlier counterexample](https://github.com/qqliu/CoPEER/blob/105523fdaf018b62eaf2883347724dfe79935611/mathematics/discoveries/entries/number-theory/fake-gaussian-positivity-counterexample.md) |
| [48](../conjectures/BaranyFurediCover/README.md) | Extension | Bárány and Füredi’s own polygon already exceeds their proposed covering bound. This PR proves the sharp ratio of 3/2 for lattice squares and constructs counterexamples of arbitrarily large lattice diameter. [Original paper, §3](https://www.renyi.hu/~barany/cikkek/84.pdf#page=5) |
| [49](../conjectures/BraunerBalancedWords/README.md) | Extension and disproof of a finiteness prediction | Restivo and Rosone printed a period-16 word. This PR shows that it lies outside the permitted expansions, so it already violates the later four-letter bound of 15. The PR also gives an infinite family with unbounded least periods. [Restivo and Rosone, p. 144](https://www.numdam.org/item/10.1051/ita/2011116.pdf#page=14) · [Brauner et al., abstract and Conjecture 4.1](https://orbi.uliege.be/bitstream/2268/230109/1/Balanced%20words%20Dec%202018.pdf) |

PR 49 explains the difference between **80 and 81**. One earlier word suffices
to violate the numerical bound. It leaves open whether there are only
finitely many four-letter exceptions. Counting the PR for its disproof of that
published prediction gives **81 primary conjectural resolutions**. It still
contributes only one PR to the 99. Including every conjecture in the three
extension rows gives 83 distinct primary conjectures with a proof or
counterexample in the collection.

### Credit and counting conventions

The later publication audit identified an earlier complete answer to the
primary question in PR 93, including the same witness and coefficient.
The records establish which statements the repository proves. Several
other entries use earlier work directly. [Earlier 13-gon solutions](../conjectures/PolygonEhrhart/README.md)

- In PR 16, Panaitopol’s nine-prime example already implies that Sun’s conjecture fails for small positive exponents. The PR gives an explicit exponent of 1/2000 and an exact certificate. [Panaitopol, p. 54](https://nntdm.net/papers/nntdm-05/NNTDM-05-2-52-54.pdf#page=3) · [Result](../conjectures/SunPrimePowers/README.md)
- Published examples or counts also supply part of the obstruction in PRs 7, 22, 28, and 68. The respective contributions include a quadratic tree-size bound, a transfer of Fano-plane counts to Narayana sums, a classification of the extremal sets modulo 17, and an exact comparison with the wheel. [Restricted trees](../conjectures/RestrictedUMinimum/README.md) · [Narayana sums](../conjectures/DefantNarayana/README.md) · [Restricted sumsets](../conjectures/BajnokRestrictedInverse/README.md) · [Wheel matchings](../conjectures/WheelMatchings/README.md)
- In PR 76, Wang’s path example already contradicts the universal reading. The PR adds a nonpath example and proves that every maximizer extends to one containing a leaf. In PR 83, path formulas of Cox, Meger and Messinger already give a counterexample. The PR constructs trees with an arbitrarily large gap. In PR 88, the authors’ own factorization gives an even-index counterexample. The PR supplies an odd squarefree one. [Wang](../conjectures/WangLocalDensity/README.md) · [Tree domination](../conjectures/EternalTreeDomination/README.md) · [Fekete polynomials](../conjectures/FeketeEquidistribution/README.md)
- An earlier assertion can lack a proof. In PR 13, Burstein and Mansour asserted the packing value. The journal paper with Hästö left the upper bound open for larger alphabets. PR 13 proves it. In PR 61, Wötzel withdrew an attempted Sidon-system proof. The PR proves the extremal asymptotic. [Packing density](../conjectures/WordPacking121/README.md) · [Wötzel’s withdrawal](https://arxiv.org/abs/2211.14011) · [Sidon systems](../conjectures/SidonSetSystems/README.md)
- Some proofs use a known identity, special case, or construction. PR 70 uses Ulas’s quadratic identity to prove positivity. In PR 79, Adell, Anoz and Lekuona had established the small-mean formula and implied the mean-one limit. The PR proves the exact mean-one formula for every sample size. PR 90 credits Bellec and Fritz and Will Sawin for the digit construction and proves that no atomless die attains the upper bound. [Stern polynomials](../conjectures/UlasStern/README.md) · [Poisson approximation](../conjectures/PoissonApproximation/README.md) · [Dice](../conjectures/BellecFritzDice/README.md)

One counterexample settles a universal assertion. Thus PR 51 disproves
part (b) of the fence-rowmotion conjecture. The count credits that part
once, including its later equivalent formulations. [Fence rowmotion](../conjectures/FenceRowmotion/README.md)

PR 22 answers the generalized-permutohedron part of Defant’s Question 6.1.
The nestohedron question remains separate. PR 24 answers two numbered questions with one
gapset. PR 75 refutes Straus’s Conjecture 1 and the one-shared-side case of
Conjecture 2 with one quadrilateral. PR 80 proves Conjecture 13 and also
answers Question 15. Each contributes one primary entry. Conversely, Liu’s
three Walker inequalities in PRs 2–4 are separately stated conjectures and
count three times. [Defant](../conjectures/DefantNarayana/README.md) · [Buchweitz sets](../conjectures/BuchweitzGapset/README.md) · [Straus](../conjectures/StrausBoundaryPolygon/README.md) · [Lucky spots](../conjectures/LuckySpots/README.md) · [Liu, equations 7.3–7.5](https://www.aimspress.com/fileOther/PDF/Math/math-05-06-428.pdf#page=15)

## Time and token consumption

| Campaign | Registered PRs | Working wall time | Uncached input | Cached input | Output | Total excluding cache | Total including cache |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| First | 10 | 35 min | 1,070,000 | 65,540,000 | 220,000 | 1,280,000 | 66,830,000 |
| Second | 50 | 6 h 42 min | 9,970,000 | 887,170,000 | 3,220,000 | 13,190,000 | 900,360,000 |
| Third | 30 | 3 h 32 min | 5,560,000 | 465,250,000 | 1,630,000 | 7,190,000 | 472,440,000 |
| **Research subtotal** | **90** | **10 h 49 min** | **16,600,000** | **1,417,960,000** | **5,070,000** | **21,670,000** | **1,439,620,000** |

Early work on PRs 1–9 has no comparable team usage total.
Each campaign counts the primary researcher and contributing agents once.
Concurrent agents share the wall clock. The second campaign spanned 12 h
15 min including a service pause of 5 h 32 min. The working clock ends at
the final hosted check. Token counters extend through each campaign's final
accounting. The cumulative figures use the unrounded counters and durations.
Each displayed figure is rounded independently. Output includes reasoning.
The service goal meter overlaps these counters and contributes no extra tokens.

The first campaign covered PRs 10–19. The second covered PRs 20–72, excluding
catalogue PR 26 and the two extensions in PRs 36 and 48. The third covered
PRs 73–102. Revisions of a result within the same PR count once. These figures
measure research. They exclude later maintenance and merging.

## Repository maintenance

The review of the 100 original pull requests started on 26 November 2026 at
21:33 UTC. The accounting cutoff is 27 November 2026 at 04:11 UTC, when the
final GitHub audit passed on `48a7ea3031586a4d86e6190c38c4907b3e6df96a`.
GitHub and a separate clean local checkout each built and replayed all 609 Lean
modules. Each audit checked 13,468 declarations and confirmed 266 exact axiom
expectations. [Final verification on GitHub](https://github.com/aliromman/math/actions/runs/45933034353/job/140289803494)

| Recorded work | Wall time | Uncached input | Cached input | Output | Total excluding cache | Total including cache |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Review and merging | 6 h 38 min | 2,820,000 | 323,320,000 | 870,000 | 3,690,000 | 327,010,000 |
| **Combined recorded work** | **17 h 27 min** | **19,420,000** | **1,741,270,000** | **5,940,000** | **25,360,000** | **1,766,630,000** |

The combined row adds the review to the three research campaigns above. The
review counts the primary session and each of the three reviewers once. Wall
time includes waits for protected CI. The total excluding cache adds uncached
input and output. The total including cache also adds cached input once.
Totals use unrounded values, with time shown to the nearest minute and tokens
to the nearest 10,000. [Accounting record in PR #102](https://github.com/aliromman/math/pull/102)

## Earlier work

PRs 1–4 and 7 document a tree-matching counterexample, three Walker
inequalities, and the restricted U-polynomial construction. In the latter
investigation, cutting the joining edge distinguished the exchanged
branches. Keeping that edge led to a pair with identical low-order cut
data. The unrestricted tree problem distinguished the pair at a higher
order. The two partial investigations are Stanley's tree isomorphism
question (PR 6) and the convex heptagon threshold (PR 9). Their finite
searches do not resolve the general questions. PR 5 concerns research policy.

## Investigations outside the result count

| Investigation | Evidence and remaining question |
| --- | --- |
| Braun–Develin and Ferroni–Higashitani | Pfeifle's angle bounds already imply the first proposed conclusion. Published counterexamples to the second appear in arXiv:2609.10513. |
| Hillion–Johnson and Kovačević | An entropy monotonicity search tested 22,000 vectors with 2–30 Bernoulli variables at eight orders. For maximum entropy of sums, optimization from 32 starts in each of 15 cases reached the conjectured value within rounding. Both global arguments remain open. |
| Dujella, Pell-system parameters and complex quintuples | Vieta descent tested 2,705,418 noninitial nodes through k ≤ 9 × 10¹⁸. Only the known repeated maximum 33,539 appeared. A separate mixed-sign rational-integer search excluded 919,901,012 candidates with r ≤ 10⁶. Its restriction leaves the complex problem open. |
| Erdős–Herzog–Piranian, polygon distance product | The Hessian at the regular odd polygon was negative in the nonrigid modes. This gives local evidence. A global bound remains open. |
| Batta–Hajdu–Pongrácz, Diophantine graphs | The search found no induced pyramid among 11,900,060 Vieta triangles with hub ≤ 10,000 and other roots ≤ 2 × 10¹¹. A separate search over 34,259,264 incidences found no specified K₃,₃ with first vertex ≤ 1,000, remaining vertices ≤ 10⁶ and first incident roots ≤ 200,000. |
| Ruderman–Erdős, Egyptian fractions | A large denominator can cover several prime divisors at once. This prevents the proposed denominator count from proving the lower bound. |
| Sagan–Swanson | A published sum-of-products proof already gives the bottom-heavy inequality. Two exact scans of the stronger type-B parity log-concavity question found no violation through n = 95. |
| Fan–Sun, loneliness spectrum | For each runner count 7–85, an exact search replaced one speed in the standard progression by two speeds at most ten times the count. It found no violation in this family. |
| Bárány–Füredi, lattice diameter | Tests with offsets at most five from square corners found no counterexample in quadrilaterals for k + 1 from 6 to 44, or centrally symmetric hexagons for k + 1 from 6 to 38. |
| Pálvölgyi, necklace division | A four-recipient heuristic found no failure in 20,000 three-color inputs of six beads per color, 1,800 of ten beads per color, or 2,800 four-color inputs of six beads per color. |
| Blitvić–Elvey Price–Troyka and Berger–Mani | For the matching pattern 121323, the first 17 Stieltjes coefficients were positive. This finite prefix leaves the moment question open. A proposed Fourier bound for sum-free sets already fails at {1,3,4} with eigenvalue −5/9. |
| Somu–Tran and Erdős–Purdy–Straus | The second campaign deferred a polygonal construction until its initial interval could be certified, and an area candidate until all triangle constraints and a published bound could be checked. The later studies are PRs 73 and 81. Each contributes once to the third campaign. |
| Rahmann–Rivals, missing-word variance | Prior work gives the leading term for fixed word length and growing alphabet. A conditioning argument suggested a sharper endpoint error. The exact source claim and error bound remain unverified. |
| Breen–Kempton–Knudson–Shumway, nonbacktracking walks | A proposed fixed-target comparison uses a positive semidefinite form on directed edges and strictness at a neighbor of the target. It still needs independent review and formalization. |
| Grid pebbling | Four pebbles per site of an index-14 lattice recover the known covering ratio 7/2. An acyclic flow restricted to radius seven with edge flows at most three failed to reach the missing residue of a different placement. The unrestricted conjecture remains open. |
| Triangular-lattice distances and Penney races | A radius-squared-315 disk improves the corresponding regular hexagon in the finite comparison. Earlier work by Balaji and colleagues tabulates stronger instances. A previously published Penney-race limit also excluded a second independent derivation. |
| Exclusions for prior work | Prior results cover the Cameron–Dey group question (Lazorec), Alikhani's integral total domination roots, Gawron's rational-root density question (Schinzel), and the hidden-forest reconstruction (Kolossváry). Later screening also found prior resolutions for Nathanson's lattice diameter problem, Fang's arcsine question, Ho's expansion question, the Pula–Song–Wanless threshold, and Brown–McMullin's reliability-root density. |

## Historical verification registers

These links identify the pre-maintenance revisions. A later change to a proof requires a new check.

### First campaign

The ten drafts are [#10](https://github.com/aliromman/math/pull/10), [#11](https://github.com/aliromman/math/pull/11), [#12](https://github.com/aliromman/math/pull/12), [#13](https://github.com/aliromman/math/pull/13), [#14](https://github.com/aliromman/math/pull/14), [#15](https://github.com/aliromman/math/pull/15), [#16](https://github.com/aliromman/math/pull/16), [#17](https://github.com/aliromman/math/pull/17), [#18](https://github.com/aliromman/math/pull/18), and [#19](https://github.com/aliromman/math/pull/19).

### Second campaign

| Draft | Mathematical result | Verification |
| --- | --- | --- |
| [#20](https://github.com/aliromman/math/pull/20) | [Minimum degree forces distinct edge-cover roots](https://github.com/aliromman/math/blob/5d7be0f9946d477930b04c502b23098ed4f14ad9/conjectures/EdgeCoverRootCount/README.md) | [Statement](https://github.com/aliromman/math/blob/5d7be0f9946d477930b04c502b23098ed4f14ad9/conjectures/EdgeCoverRootCount/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/5d7be0f9946d477930b04c502b23098ed4f14ad9/conjectures/EdgeCoverRootCount/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45679480883/job/139435875381) |
| [#21](https://github.com/aliromman/math/pull/21) | [Prove Kölbl’s reflexive simplex maximizes the canonical-line span](https://github.com/aliromman/math/blob/d8dffa5c5f845e3926754e15475ad6554fbd29ab/conjectures/KolblSimplexRoots/README.md) | [Statement](https://github.com/aliromman/math/blob/d8dffa5c5f845e3926754e15475ad6554fbd29ab/conjectures/KolblSimplexRoots/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/d8dffa5c5f845e3926754e15475ad6554fbd29ab/conjectures/KolblSimplexRoots/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45681498292/job/139442929654) |
| [#22](https://github.com/aliromman/math/pull/22) | [The Fano plane gives a Narayana sum with four nonreal roots](https://github.com/aliromman/math/blob/a5cb492a3b08718764bed02a2831dba979c9402f/conjectures/DefantNarayana/README.md) | [Statement](https://github.com/aliromman/math/blob/a5cb492a3b08718764bed02a2831dba979c9402f/conjectures/DefantNarayana/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/a5cb492a3b08718764bed02a2831dba979c9402f/conjectures/DefantNarayana/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45682222225/job/139445439210) |
| [#23](https://github.com/aliromman/math/pull/23) | [Infinitely many positive shifts rule out triangular Diophantine pairs](https://github.com/aliromman/math/blob/c2bcf6ea244f2a25f1b63bede754d6c060701c04/conjectures/TriangularSporadic/README.md) | [Statement](https://github.com/aliromman/math/blob/c2bcf6ea244f2a25f1b63bede754d6c060701c04/conjectures/TriangularSporadic/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/c2bcf6ea244f2a25f1b63bede754d6c060701c04/conjectures/TriangularSporadic/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45683054946/job/139448332527) |
| [#24](https://github.com/aliromman/math/pull/24) | [A numerical semigroup has Buchweitz obstruction set {2,4}](https://github.com/aliromman/math/blob/212750d415b40370dad8f0e2aa482fd071cf1bf6/conjectures/BuchweitzGapset/README.md) | [Statement](https://github.com/aliromman/math/blob/212750d415b40370dad8f0e2aa482fd071cf1bf6/conjectures/BuchweitzGapset/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/212750d415b40370dad8f0e2aa482fd071cf1bf6/conjectures/BuchweitzGapset/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45684667055/job/139453979083) |
| [#25](https://github.com/aliromman/math/pull/25) | [Prove the even-tree bound on independence-root modulus](https://github.com/aliromman/math/blob/62a8ea73c9cbff20832ea52cfa1556c63a2ad028/conjectures/BrownCameronEvenTrees/README.md) | [Statement](https://github.com/aliromman/math/blob/62a8ea73c9cbff20832ea52cfa1556c63a2ad028/conjectures/BrownCameronEvenTrees/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/62a8ea73c9cbff20832ea52cfa1556c63a2ad028/conjectures/BrownCameronEvenTrees/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45685210669/job/139455879457) |
| [#27](https://github.com/aliromman/math/pull/27) | [Binary-pattern progressions exceed the predicted bound by an unbounded factor](https://github.com/aliromman/math/blob/69444d0db1364bf6fac20caf1b9e01d0a0ffbb42/conjectures/SobolewskiPatternBound/README.md) | [Statement](https://github.com/aliromman/math/blob/69444d0db1364bf6fac20caf1b9e01d0a0ffbb42/conjectures/SobolewskiPatternBound/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/69444d0db1364bf6fac20caf1b9e01d0a0ffbb42/conjectures/SobolewskiPatternBound/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45686435576/job/139460150703) |
| [#28](https://github.com/aliromman/math/pull/28) | [Quadratic residues form a second extremal family for restricted triple sums](https://github.com/aliromman/math/blob/1978df3cbab28d706239fd31351e15c0d03657c3/conjectures/BajnokRestrictedInverse/README.md) | [Statement](https://github.com/aliromman/math/blob/1978df3cbab28d706239fd31351e15c0d03657c3/conjectures/BajnokRestrictedInverse/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/1978df3cbab28d706239fd31351e15c0d03657c3/conjectures/BajnokRestrictedInverse/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45686736094/job/139461195181) |
| [#29](https://github.com/aliromman/math/pull/29) | [Prove the independence-root modulus bound for every finite graph](https://github.com/aliromman/math/blob/f4bee61ac4d3435fcb9739ef5fac753b5a99e521/conjectures/BrownCameronGraphModulus/README.md) | [Statement](https://github.com/aliromman/math/blob/f4bee61ac4d3435fcb9739ef5fac753b5a99e521/conjectures/BrownCameronGraphModulus/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/f4bee61ac4d3435fcb9739ef5fac753b5a99e521/conjectures/BrownCameronGraphModulus/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45687090212/job/139462433121) |
| [#30](https://github.com/aliromman/math/pull/30) | [Arbitrarily many matroid face counts agree before the facets differ](https://github.com/aliromman/math/blob/e6819d73c604c1353af6f47e097f053ccef3ffeb/conjectures/FerroniFacePrefix/README.md) | [Statement](https://github.com/aliromman/math/blob/e6819d73c604c1353af6f47e097f053ccef3ffeb/conjectures/FerroniFacePrefix/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/e6819d73c604c1353af6f47e097f053ccef3ffeb/conjectures/FerroniFacePrefix/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45688415895/job/139467068563) |
| [#31](https://github.com/aliromman/math/pull/31) | [A root rotation improves every proposed extremizer for the five-leaf tree](https://github.com/aliromman/math/blob/0be94e742c2c0ef84f2f917a2e7998dbcd855e53/conjectures/WagnerTreeInducibility/README.md) | [Statement](https://github.com/aliromman/math/blob/0be94e742c2c0ef84f2f917a2e7998dbcd855e53/conjectures/WagnerTreeInducibility/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/0be94e742c2c0ef84f2f917a2e7998dbcd855e53/conjectures/WagnerTreeInducibility/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45688930917/job/139468884781) |
| [#32](https://github.com/aliromman/math/pull/32) | [Three fair dice that neither Hur–Kim move can change](https://github.com/aliromman/math/blob/7747f8268fca38df612d23f8b673b5dd53ccba4c/conjectures/HurKimFairDice/README.md) | [Statement](https://github.com/aliromman/math/blob/7747f8268fca38df612d23f8b673b5dd53ccba4c/conjectures/HurKimFairDice/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/7747f8268fca38df612d23f8b673b5dd53ccba4c/conjectures/HurKimFairDice/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45691064713/job/139476322239) |
| [#33](https://github.com/aliromman/math/pull/33) | [Prove the sharp probability bound for the Alabama paradox](https://github.com/aliromman/math/blob/0c3c2604835ad02ba6bee87646d0fb5204bad3ef/conjectures/AlabamaParadox/README.md) | [Statement](https://github.com/aliromman/math/blob/0c3c2604835ad02ba6bee87646d0fb5204bad3ef/conjectures/AlabamaParadox/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/0c3c2604835ad02ba6bee87646d0fb5204bad3ef/conjectures/AlabamaParadox/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45691494445/job/139477817546) |
| [#34](https://github.com/aliromman/math/pull/34) | [Three caterpillars beat the proposed profile boundary for every k ≥ 7](https://github.com/aliromman/math/blob/23bc4900eb74aae591ae02e97761fdc77698da52/conjectures/BroschPugesTreeProfile/README.md) | [Statement](https://github.com/aliromman/math/blob/23bc4900eb74aae591ae02e97761fdc77698da52/conjectures/BroschPugesTreeProfile/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/23bc4900eb74aae591ae02e97761fdc77698da52/conjectures/BroschPugesTreeProfile/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45693639233/job/139485257501) |
| [#35](https://github.com/aliromman/math/pull/35) | [Fair words have a monic counting polynomial at every length](https://github.com/aliromman/math/blob/f5c474b0df4cec4ccb1fd5b47bb32c2bfbd53305/conjectures/CernyFairWords/README.md) | [Statement](https://github.com/aliromman/math/blob/f5c474b0df4cec4ccb1fd5b47bb32c2bfbd53305/conjectures/CernyFairWords/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/f5c474b0df4cec4ccb1fd5b47bb32c2bfbd53305/conjectures/CernyFairWords/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45693341802/job/139484225159) |
| [#37](https://github.com/aliromman/math/pull/37) | [Compute the exact three-state Alabama paradox probability for every seat increase](https://github.com/aliromman/math/blob/ecf6ea58b957a303058b44ab974fe2b297e8ea34/conjectures/McCuneSeatJumps/README.md) | [Statement](https://github.com/aliromman/math/blob/ecf6ea58b957a303058b44ab974fe2b297e8ea34/conjectures/McCuneSeatJumps/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/ecf6ea58b957a303058b44ab974fe2b297e8ea34/conjectures/McCuneSeatJumps/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45698621013/job/139502525201) |
| [#38](https://github.com/aliromman/math/pull/38) | [Classify irreducible signed quiddities at every real Hecke parameter q ≥ 4](https://github.com/aliromman/math/blob/e75e562e14d5431cfde9631a6fc34727671aed1b/conjectures/MabilatGoldenQuiddities/README.md) | [Statement](https://github.com/aliromman/math/blob/e75e562e14d5431cfde9631a6fc34727671aed1b/conjectures/MabilatGoldenQuiddities/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/e75e562e14d5431cfde9631a6fc34727671aed1b/conjectures/MabilatGoldenQuiddities/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45696356007/job/139494656320) |
| [#39](https://github.com/aliromman/math/pull/39) | [An infinite family of odd graphs has the maximal sandpile identity for every sink](https://github.com/aliromman/math/blob/4cc7514b5cd125dd7512b43082e1d5f15a689db7/conjectures/GaoLiSandpile/README.md) | [Statement](https://github.com/aliromman/math/blob/4cc7514b5cd125dd7512b43082e1d5f15a689db7/conjectures/GaoLiSandpile/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/4cc7514b5cd125dd7512b43082e1d5f15a689db7/conjectures/GaoLiSandpile/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45699918572/job/139507028123) |
| [#40](https://github.com/aliromman/math/pull/40) | [Two matroids agree on every face count but differ by one vertex–face incidence](https://github.com/aliromman/math/blob/8c27e3ac6e8e418b3e09101b8958f3e113876acc/conjectures/SplitMatroidFlags/README.md) | [Statement](https://github.com/aliromman/math/blob/8c27e3ac6e8e418b3e09101b8958f3e113876acc/conjectures/SplitMatroidFlags/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/8c27e3ac6e8e418b3e09101b8958f3e113876acc/conjectures/SplitMatroidFlags/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45701580591/job/139512769425) |
| [#41](https://github.com/aliromman/math/pull/41) | [Seven points with four triangle shapes form a regular heptagon](https://github.com/aliromman/math/blob/09b4aa8dac511bc84a44ef0f2b2aee8b9546e6d1/conjectures/PalssonYuTriangles/README.md) | [Statement](https://github.com/aliromman/math/blob/09b4aa8dac511bc84a44ef0f2b2aee8b9546e6d1/conjectures/PalssonYuTriangles/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/09b4aa8dac511bc84a44ef0f2b2aee8b9546e6d1/conjectures/PalssonYuTriangles/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45706238890/job/139528831151) |
| [#42](https://github.com/aliromman/math/pull/42) | [A ten-letter word disproves Fang’s bound for most frequent subwords](https://github.com/aliromman/math/blob/02063cb4fe2d093eff9311d7ad39d51af77e9e6a/conjectures/FangSubwordLength/README.md) | [Statement](https://github.com/aliromman/math/blob/02063cb4fe2d093eff9311d7ad39d51af77e9e6a/conjectures/FangSubwordLength/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/02063cb4fe2d093eff9311d7ad39d51af77e9e6a/conjectures/FangSubwordLength/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45703247109/job/139518532543) |
| [#43](https://github.com/aliromman/math/pull/43) | [Classify the trees with the most and fewest duplication–loss histories](https://github.com/aliromman/math/blob/4321d51fb8192cfb8a2ff895b2a9aa56ac084e60/conjectures/ChauveHistoryGrowth/README.md) | [Statement](https://github.com/aliromman/math/blob/4321d51fb8192cfb8a2ff895b2a9aa56ac084e60/conjectures/ChauveHistoryGrowth/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/4321d51fb8192cfb8a2ff895b2a9aa56ac084e60/conjectures/ChauveHistoryGrowth/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45705692754/job/139526963807) |
| [#44](https://github.com/aliromman/math/pull/44) | [Four extra cells disprove Hwang’s extremal permanent conjecture](https://github.com/aliromman/math/blob/04bf1ad39c9035057f282739773dc586e4a02ae7/conjectures/HwangPermanent/README.md) | [Statement](https://github.com/aliromman/math/blob/04bf1ad39c9035057f282739773dc586e4a02ae7/conjectures/HwangPermanent/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/04bf1ad39c9035057f282739773dc586e4a02ae7/conjectures/HwangPermanent/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45708368443/job/139536073007) |
| [#45](https://github.com/aliromman/math/pull/45) | [An optimal power of a permutation changes just one cycle length](https://github.com/aliromman/math/blob/36457744c38b567e557b4397f7e6b8f704383369/conjectures/LarsonPowerMap/README.md) | [Statement](https://github.com/aliromman/math/blob/36457744c38b567e557b4397f7e6b8f704383369/conjectures/LarsonPowerMap/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/36457744c38b567e557b4397f7e6b8f704383369/conjectures/LarsonPowerMap/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45708007446/job/139534836560) |
| [#46](https://github.com/aliromman/math/pull/46) | [A two-class decomposition counts cycles avoiding 3412 and 213](https://github.com/aliromman/math/blob/ca54ffc474202b2fbd5497faa956416bbb361073/conjectures/ArcherCycles/README.md) | [Statement](https://github.com/aliromman/math/blob/ca54ffc474202b2fbd5497faa956416bbb361073/conjectures/ArcherCycles/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/ca54ffc474202b2fbd5497faa956416bbb361073/conjectures/ArcherCycles/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45710677774/job/139543972732) |
| [#47](https://github.com/aliromman/math/pull/47) | [Nonsquare minimum totally concave polyominoes exist at every order above three](https://github.com/aliromman/math/blob/1f814897835080c1384c4e8f2eb1295fcd1b4c68/conjectures/BarequetRectangularPolyomino/README.md) | [Statement](https://github.com/aliromman/math/blob/1f814897835080c1384c4e8f2eb1295fcd1b4c68/conjectures/BarequetRectangularPolyomino/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/1f814897835080c1384c4e8f2eb1295fcd1b4c68/conjectures/BarequetRectangularPolyomino/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45711311294/job/139546143870) |
| [#49](https://github.com/aliromman/math/pull/49) | [Four letters give infinitely many exceptional balanced words](https://github.com/aliromman/math/blob/1adcb9500965d0b50103d6e438c8002e04dd7d1f/conjectures/BraunerBalancedWords/README.md) | [Statement](https://github.com/aliromman/math/blob/1adcb9500965d0b50103d6e438c8002e04dd7d1f/conjectures/BraunerBalancedWords/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/1adcb9500965d0b50103d6e438c8002e04dd7d1f/conjectures/BraunerBalancedWords/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45714066934/job/139555514471) |
| [#50](https://github.com/aliromman/math/pull/50) | [A sharp auxiliary-heap threshold for every finite-depth impartial game](https://github.com/aliromman/math/blob/040f9f94a0f066fe3e6c798e0c08e330f537d7db/conjectures/SelectiveCompound/README.md) | [Statement](https://github.com/aliromman/math/blob/040f9f94a0f066fe3e6c798e0c08e330f537d7db/conjectures/SelectiveCompound/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/040f9f94a0f066fe3e6c798e0c08e330f537d7db/conjectures/SelectiveCompound/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45715385882/job/139559991706) |
| [#51](https://github.com/aliromman/math/pull/51) | [A 32-element fence breaks the predicted rowmotion average](https://github.com/aliromman/math/blob/b78b43bea8713d22237982bb3f45e96d095a0b8c/conjectures/FenceRowmotion/README.md) | [Statement](https://github.com/aliromman/math/blob/b78b43bea8713d22237982bb3f45e96d095a0b8c/conjectures/FenceRowmotion/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/b78b43bea8713d22237982bb3f45e96d095a0b8c/conjectures/FenceRowmotion/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45716442385/job/139563592701) |
| [#52](https://github.com/aliromman/math/pull/52) | [More subsets are product-dominant than quotient-dominant in generalized dihedral groups](https://github.com/aliromman/math/blob/53cf96dac7d827d3500752546741f5bdf732afd5/conjectures/AscoliDihedralDominance/README.md) | [Statement](https://github.com/aliromman/math/blob/53cf96dac7d827d3500752546741f5bdf732afd5/conjectures/AscoliDihedralDominance/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/53cf96dac7d827d3500752546741f5bdf732afd5/conjectures/AscoliDihedralDominance/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45717530460/job/139567323486) |
| [#53](https://github.com/aliromman/math/pull/53) | [Connected bipartite graphs with difference index d and sum index d + 1](https://github.com/aliromman/math/blob/284f382d21f6a6aba1f215a6a1ae7b2fed4f9ba8/conjectures/HaslegraveBipartite/README.md) | [Statement](https://github.com/aliromman/math/blob/284f382d21f6a6aba1f215a6a1ae7b2fed4f9ba8/conjectures/HaslegraveBipartite/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/284f382d21f6a6aba1f215a6a1ae7b2fed4f9ba8/conjectures/HaslegraveBipartite/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45718166616/job/139569454911) |
| [#54](https://github.com/aliromman/math/pull/54) | [Two six-step Tamari rowmotion orbits have different down-degree sums](https://github.com/aliromman/math/blob/34271731768f03ebdfbed659de8da2c7b5426e76/conjectures/DefantLinHomometry/README.md) | [Statement](https://github.com/aliromman/math/blob/34271731768f03ebdfbed659de8da2c7b5426e76/conjectures/DefantLinHomometry/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/34271731768f03ebdfbed659de8da2c7b5426e76/conjectures/DefantLinHomometry/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45718758646/job/139571439112) |
| [#55](https://github.com/aliromman/math/pull/55) | [Realize one half-power voter in every committee of at least six](https://github.com/aliromman/math/blob/9dce57f64add0c736a61d36a11859165357b55d2/conjectures/KurzBanzhaf/README.md) | [Statement](https://github.com/aliromman/math/blob/9dce57f64add0c736a61d36a11859165357b55d2/conjectures/KurzBanzhaf/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/9dce57f64add0c736a61d36a11859165357b55d2/conjectures/KurzBanzhaf/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45719414575/job/139573662131) |
| [#56](https://github.com/aliromman/math/pull/56) | [Bound the exclusive sum number of a graph using only its sum index](https://github.com/aliromman/math/blob/b7e310dd370b3b93df3980a5ad8440152e0180d7/conjectures/ExclusiveSumBound/README.md) | [Statement](https://github.com/aliromman/math/blob/b7e310dd370b3b93df3980a5ad8440152e0180d7/conjectures/ExclusiveSumBound/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/b7e310dd370b3b93df3980a5ad8440152e0180d7/conjectures/ExclusiveSumBound/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45719956871/job/139575476887) |
| [#57](https://github.com/aliromman/math/pull/57) | [Prove the reciprocal-distance pebbling bound on every pendant hypercube](https://github.com/aliromman/math/blob/f55ac5d51e84faba3a2c90c3d32575e884ef02b6/conjectures/YangYergerZhouCube/README.md) | [Statement](https://github.com/aliromman/math/blob/f55ac5d51e84faba3a2c90c3d32575e884ef02b6/conjectures/YangYergerZhouCube/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/f55ac5d51e84faba3a2c90c3d32575e884ef02b6/conjectures/YangYergerZhouCube/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45720352803/job/139576836133) |
| [#58](https://github.com/aliromman/math/pull/58) | [Prove a uniform Banzhaf approximation gap for weighted voting rules](https://github.com/aliromman/math/blob/0ebf481b76157f57540e39418392416b9ea63ac0/conjectures/KurzWeighted/README.md) | [Statement](https://github.com/aliromman/math/blob/0ebf481b76157f57540e39418392416b9ea63ac0/conjectures/KurzWeighted/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/0ebf481b76157f57540e39418392416b9ea63ac0/conjectures/KurzWeighted/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45720867755/job/139578547701) |
| [#59](https://github.com/aliromman/math/pull/59) | [Determine the sharp density of monochromatic subset sums for every number of colors](https://github.com/aliromman/math/blob/d3b7530c237906402c2971590a4c2799714f8e80/conjectures/CFPLogDensity/README.md) | [Statement](https://github.com/aliromman/math/blob/d3b7530c237906402c2971590a4c2799714f8e80/conjectures/CFPLogDensity/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/d3b7530c237906402c2971590a4c2799714f8e80/conjectures/CFPLogDensity/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45721529407/job/139580787415) |
| [#60](https://github.com/aliromman/math/pull/60) | [Every finite set of positive integers is a bipartite score set](https://github.com/aliromman/math/blob/5afbdcd5b9c868256421767bbb7c09bb9af27a0f/conjectures/BipartiteScoreSets/README.md) | [Statement](https://github.com/aliromman/math/blob/5afbdcd5b9c868256421767bbb7c09bb9af27a0f/conjectures/BipartiteScoreSets/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/5afbdcd5b9c868256421767bbb7c09bb9af27a0f/conjectures/BipartiteScoreSets/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45723886182/job/139588697079) |
| [#61](https://github.com/aliromman/math/pull/61) | [Prove the sharp asymptotic size of Sidon set systems](https://github.com/aliromman/math/blob/1fb4a95d838ad1fb81752b1926acc66ae7e443ca/conjectures/SidonSetSystems/README.md) | [Statement](https://github.com/aliromman/math/blob/1fb4a95d838ad1fb81752b1926acc66ae7e443ca/conjectures/SidonSetSystems/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/1fb4a95d838ad1fb81752b1926acc66ae7e443ca/conjectures/SidonSetSystems/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45724977539/job/139592407361) |
| [#62](https://github.com/aliromman/math/pull/62) | [Classify the 40 possible 105-sided dice in standard-sum games](https://github.com/aliromman/math/blob/4a1587e3fd417b4897c5de2402677298e676aed3/conjectures/GallianRusinDice/README.md) | [Statement](https://github.com/aliromman/math/blob/4a1587e3fd417b4897c5de2402677298e676aed3/conjectures/GallianRusinDice/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/4a1587e3fd417b4897c5de2402677298e676aed3/conjectures/GallianRusinDice/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45725153637/job/139593020843) |
| [#63](https://github.com/aliromman/math/pull/63) | [Prove that four dice suffice for every admissible 30-sided die](https://github.com/aliromman/math/blob/6792709c95e3525758cb4c8cba06635ec3fc9705/conjectures/GallianRusinGame/README.md) | [Statement](https://github.com/aliromman/math/blob/6792709c95e3525758cb4c8cba06635ec3fc9705/conjectures/GallianRusinGame/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/6792709c95e3525758cb4c8cba06635ec3fc9705/conjectures/GallianRusinGame/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45725752009/job/139595053524) |
| [#64](https://github.com/aliromman/math/pull/64) | [Disprove the zig-zag primality criterion with thirteen squares](https://github.com/aliromman/math/blob/9514cdb7177bb8d780fef92be74d27455afad07a/conjectures/PolyominoPrimality/README.md) | [Statement](https://github.com/aliromman/math/blob/9514cdb7177bb8d780fef92be74d27455afad07a/conjectures/PolyominoPrimality/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/9514cdb7177bb8d780fef92be74d27455afad07a/conjectures/PolyominoPrimality/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45727873867/job/139602207222) |
| [#65](https://github.com/aliromman/math/pull/65) | [Prove that every prime-square times prime face count admits exactly 22 dice](https://github.com/aliromman/math/blob/f53bc59a80ac5378dfc30907749277920d12a41f/conjectures/GallianRusinPrimeSquare/README.md) | [Statement](https://github.com/aliromman/math/blob/f53bc59a80ac5378dfc30907749277920d12a41f/conjectures/GallianRusinPrimeSquare/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/f53bc59a80ac5378dfc30907749277920d12a41f/conjectures/GallianRusinPrimeSquare/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45728167102/job/139603198687) |
| [#66](https://github.com/aliromman/math/pull/66) | [The first sum in a random sumset starts at half the hole count](https://github.com/aliromman/math/blob/7b343544e92b1f918e75e36dbc11d9247451481f/conjectures/MissingSumFringes/First/README.md) | [Statement](https://github.com/aliromman/math/blob/7b343544e92b1f918e75e36dbc11d9247451481f/conjectures/MissingSumFringes/First/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/7b343544e92b1f918e75e36dbc11d9247451481f/conjectures/MissingSumFringes/First/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45767215468/job/139730890026) |
| [#67](https://github.com/aliromman/math/pull/67) | [The longest run in a random sumset starts at half the hole count](https://github.com/aliromman/math/blob/49e76abc90fd3b76645e5c5e9fb6a0da29fe1ec8/conjectures/MissingSumFringes/Longest/README.md) | [Statement](https://github.com/aliromman/math/blob/49e76abc90fd3b76645e5c5e9fb6a0da29fe1ec8/conjectures/MissingSumFringes/Longest/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/49e76abc90fd3b76645e5c5e9fb6a0da29fe1ec8/conjectures/MissingSumFringes/Longest/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45767692644/job/139732488493) |
| [#68](https://github.com/aliromman/math/pull/68) | [Twelve points disprove the wheel maximum for ten-crossing matchings](https://github.com/aliromman/math/blob/d0990c5fd782937c436940ae31f81bdc14fd55af/conjectures/WheelMatchings/README.md) | [Statement](https://github.com/aliromman/math/blob/d0990c5fd782937c436940ae31f81bdc14fd55af/conjectures/WheelMatchings/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/d0990c5fd782937c436940ae31f81bdc14fd55af/conjectures/WheelMatchings/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45767974969/job/139733412056) |
| [#69](https://github.com/aliromman/math/pull/69) | [Seven letters disprove unimodality of consecutive pattern counts](https://github.com/aliromman/math/blob/da590ef1ce5cb2ac0a23a3fafd5253063998e593/conjectures/ConsecutivePatternValley/README.md) | [Statement](https://github.com/aliromman/math/blob/da590ef1ce5cb2ac0a23a3fafd5253063998e593/conjectures/ConsecutivePatternValley/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/da590ef1ce5cb2ac0a23a3fafd5253063998e593/conjectures/ConsecutivePatternValley/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45768657712/job/139735688430) |
| [#70](https://github.com/aliromman/math/pull/70) | [Ulas’s Stern polynomials are positive and their prime divisors are exactly 1 modulo 3](https://github.com/aliromman/math/blob/1acc5bf627a6fa727f26e038d4327632328e8b4c/conjectures/UlasStern/README.md) | [Statement](https://github.com/aliromman/math/blob/1acc5bf627a6fa727f26e038d4327632328e8b4c/conjectures/UlasStern/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/1acc5bf627a6fa727f26e038d4327632328e8b4c/conjectures/UlasStern/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45769026041/job/139736900689) |
| [#71](https://github.com/aliromman/math/pull/71) | [Prove the partition period and the exact onset for every odd forbidden sum](https://github.com/aliromman/math/blob/a30ef138c3548ceb9e2f7b9f2692ed60e28aaebf/conjectures/TanWuHon/README.md) | [Statement](https://github.com/aliromman/math/blob/a30ef138c3548ceb9e2f7b9f2692ed60e28aaebf/conjectures/TanWuHon/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/a30ef138c3548ceb9e2f7b9f2692ed60e28aaebf/conjectures/TanWuHon/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45769601314/job/139738787007) |
| [#72](https://github.com/aliromman/math/pull/72) | [Prove that consecutive permutation patterns persist between their inversion thresholds](https://github.com/aliromman/math/blob/f90cb86baebde1db8a24300bc97ba761329355c6/conjectures/ConsecutiveThreshold/README.md) | [Statement](https://github.com/aliromman/math/blob/f90cb86baebde1db8a24300bc97ba761329355c6/conjectures/ConsecutiveThreshold/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/f90cb86baebde1db8a24300bc97ba761329355c6/conjectures/ConsecutiveThreshold/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45771211303/job/139744023745) |

### Third campaign

| PR | Discovery | Verification |
| --- | --- | --- |
| [#73](https://github.com/aliromman/math/pull/73) | [Every positive integer is a practical number plus two polygonal numbers in exactly six orders above three](https://github.com/aliromman/math/blob/8bd681627f4936632074973d5b52eb5d4a65d7e9/conjectures/PracticalPolygons/README.md) | [Statement](https://github.com/aliromman/math/blob/8bd681627f4936632074973d5b52eb5d4a65d7e9/conjectures/PracticalPolygons/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/8bd681627f4936632074973d5b52eb5d4a65d7e9/conjectures/PracticalPolygons/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45873689141/job/140095283600) |
| [#74](https://github.com/aliromman/math/pull/74) | [One coin bias breaks Penney race monotonicity at every length cap](https://github.com/aliromman/math/blob/77447a49e41d214f3285fb301826752b8964674f/conjectures/PenneyBias/README.md) | [Statement](https://github.com/aliromman/math/blob/77447a49e41d214f3285fb301826752b8964674f/conjectures/PenneyBias/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/77447a49e41d214f3285fb301826752b8964674f/conjectures/PenneyBias/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45875003954/job/140099746017) |
| [#75](https://github.com/aliromman/math/pull/75) | [A nonagon beats the regular heptagon in Straus’s area conjecture](https://github.com/aliromman/math/blob/4f13c326e16e2f1ea7da77e98cdfe08e013eac4c/conjectures/StrausBoundaryPolygon/README.md) | [Statement](https://github.com/aliromman/math/blob/4f13c326e16e2f1ea7da77e98cdfe08e013eac4c/conjectures/StrausBoundaryPolygon/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/4f13c326e16e2f1ea7da77e98cdfe08e013eac4c/conjectures/StrausBoundaryPolygon/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45875527891/job/140101513926) |
| [#76](https://github.com/aliromman/math/pull/76) | [A leafless subtree maximizes local density in a tree with six leaves](https://github.com/aliromman/math/blob/12e8219fc7821d3b33ad6e637eb983559e528dda/conjectures/WangLocalDensity/README.md) | [Statement](https://github.com/aliromman/math/blob/12e8219fc7821d3b33ad6e637eb983559e528dda/conjectures/WangLocalDensity/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/12e8219fc7821d3b33ad6e637eb983559e528dda/conjectures/WangLocalDensity/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45876634267/job/140105252070) |
| [#77](https://github.com/aliromman/math/pull/77) | [A sharp sum bound for distinct positive factors](https://github.com/aliromman/math/blob/d356e28732822dd92250ed1bb7d88735536ea6da/conjectures/KarlovskySumBound/README.md) | [Statement](https://github.com/aliromman/math/blob/d356e28732822dd92250ed1bb7d88735536ea6da/conjectures/KarlovskySumBound/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/d356e28732822dd92250ed1bb7d88735536ea6da/conjectures/KarlovskySumBound/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45877337625/job/140107635889) |
| [#78](https://github.com/aliromman/math/pull/78) | [Classify the multipliers and tuples attaining Karlovsky’s sum bound](https://github.com/aliromman/math/blob/01b53ade9bccb950ed87fa0b1edb8bfa9b58ff92/conjectures/KarlovskySumAttainment/README.md) | [Statement](https://github.com/aliromman/math/blob/01b53ade9bccb950ed87fa0b1edb8bfa9b58ff92/conjectures/KarlovskySumAttainment/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/01b53ade9bccb950ed87fa0b1edb8bfa9b58ff92/conjectures/KarlovskySumAttainment/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45877800833/job/140109203248) |
| [#79](https://github.com/aliromman/math/pull/79) | [Zero successes give the exact binomial–Poisson distance at small means](https://github.com/aliromman/math/blob/7604d09312a90028829bbcafb062320540354ae6/conjectures/PoissonApproximation/README.md) | [Statement](https://github.com/aliromman/math/blob/7604d09312a90028829bbcafb062320540354ae6/conjectures/PoissonApproximation/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/7604d09312a90028829bbcafb062320540354ae6/conjectures/PoissonApproximation/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45878337744/job/140111022675) |
| [#80](https://github.com/aliromman/math/pull/80) | [An exact formula for every lucky spot in a parking function](https://github.com/aliromman/math/blob/630f442eaca158f78541a2850870e88e55f34a10/conjectures/LuckySpots/README.md) | [Statement](https://github.com/aliromman/math/blob/630f442eaca158f78541a2850870e88e55f34a10/conjectures/LuckySpots/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/630f442eaca158f78541a2850870e88e55f34a10/conjectures/LuckySpots/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45878859854/job/140112763482) |
| [#81](https://github.com/aliromman/math/pull/81) | [Determine the sharp area ratio for a largest triangle with a boundary side](https://github.com/aliromman/math/blob/28c7d1029a507713eb1c248b76e75bf4ae062569/conjectures/ErdosPurdyStraus/README.md) | [Statement](https://github.com/aliromman/math/blob/28c7d1029a507713eb1c248b76e75bf4ae062569/conjectures/ErdosPurdyStraus/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/28c7d1029a507713eb1c248b76e75bf4ae062569/conjectures/ErdosPurdyStraus/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45879984067/job/140116596280) |
| [#82](https://github.com/aliromman/math/pull/82) | [Four draws reverse Campbell’s coupon-collection inequality](https://github.com/aliromman/math/blob/343b309e91196185e049a454ee92a3c4b72105a0/conjectures/CampbellCoupons/README.md) | [Statement](https://github.com/aliromman/math/blob/343b309e91196185e049a454ee92a3c4b72105a0/conjectures/CampbellCoupons/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/343b309e91196185e049a454ee92a3c4b72105a0/conjectures/CampbellCoupons/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45880858374/job/140119552408) |
| [#83](https://github.com/aliromman/math/pull/83) | [The gap in a tree domination conjecture can be arbitrarily large](https://github.com/aliromman/math/blob/6535acc2ce026ceca2da4646a5576e0d4be6884d/conjectures/EternalTreeDomination/README.md) | [Statement](https://github.com/aliromman/math/blob/6535acc2ce026ceca2da4646a5576e0d4be6884d/conjectures/EternalTreeDomination/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/6535acc2ce026ceca2da4646a5576e0d4be6884d/conjectures/EternalTreeDomination/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45881661018/job/140122225330) |
| [#84](https://github.com/aliromman/math/pull/84) | [Beat the proposed packing density of 2413 with an explicit weighted permutation](https://github.com/aliromman/math/blob/005529e656d15bee60f2b20db39b6da8adddf8fd/conjectures/PresuttiStromquist/README.md) | [Statement](https://github.com/aliromman/math/blob/005529e656d15bee60f2b20db39b6da8adddf8fd/conjectures/PresuttiStromquist/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/005529e656d15bee60f2b20db39b6da8adddf8fd/conjectures/PresuttiStromquist/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45887632192/job/140142208130) |
| [#85](https://github.com/aliromman/math/pull/85) | [Four divides every Markov coefficient inside the critical triangle](https://github.com/aliromman/math/blob/1e90ed1766e4787559e1bcce155f8ab61b360298/conjectures/MarkovFactorFour/README.md) | [Statement](https://github.com/aliromman/math/blob/1e90ed1766e4787559e1bcce155f8ab61b360298/conjectures/MarkovFactorFour/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/1e90ed1766e4787559e1bcce155f8ab61b360298/conjectures/MarkovFactorFour/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45883770827/job/140129282008) |
| [#86](https://github.com/aliromman/math/pull/86) | [Locate the coefficient four in every Markov polynomial](https://github.com/aliromman/math/blob/54acfb91031d031ea48364c45fa570d74ad190bb/conjectures/MarkovNearestFour/README.md) | [Statement](https://github.com/aliromman/math/blob/54acfb91031d031ea48364c45fa570d74ad190bb/conjectures/MarkovNearestFour/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/54acfb91031d031ea48364c45fa570d74ad190bb/conjectures/MarkovNearestFour/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45884762165/job/140132582328) |
| [#87](https://github.com/aliromman/math/pull/87) | [Prove every maximal planar hypertriangulation is maximum](https://github.com/aliromman/math/blob/0f355ebd2e25857548fed268390f4ed6703a8a51/conjectures/Hypertriangulations/README.md) | [Statement](https://github.com/aliromman/math/blob/0f355ebd2e25857548fed268390f4ed6703a8a51/conjectures/Hypertriangulations/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/0f355ebd2e25857548fed268390f4ed6703a8a51/conjectures/Hypertriangulations/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45886249713/job/140137558180) |
| [#88](https://github.com/aliromman/math/pull/88) | [Disprove equidistribution for a cyclotomic factor of an odd Fekete polynomial](https://github.com/aliromman/math/blob/18c3212f968ec5d4d38e480c5c9c50267ac60288/conjectures/FeketeEquidistribution/README.md) | [Statement](https://github.com/aliromman/math/blob/18c3212f968ec5d4d38e480c5c9c50267ac60288/conjectures/FeketeEquidistribution/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/18c3212f968ec5d4d38e480c5c9c50267ac60288/conjectures/FeketeEquidistribution/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45887380374/job/140141352426) |
| [#89](https://github.com/aliromman/math/pull/89) | [Three transitive groups disprove the proposed six-cycle bound](https://github.com/aliromman/math/blob/39d96f60c908222878537a862a1aa9f3dbede582/conjectures/MaTangCarousel/README.md) | [Statement](https://github.com/aliromman/math/blob/39d96f60c908222878537a862a1aa9f3dbede582/conjectures/MaTangCarousel/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/39d96f60c908222878537a862a1aa9f3dbede582/conjectures/MaTangCarousel/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45888577411/job/140145317745) |
| [#90](https://github.com/aliromman/math/pull/90) | [No die can attain the two-thirds bound in Beat the Average](https://github.com/aliromman/math/blob/b421be9d57deee245b872b3273f4b12012b51d83/conjectures/BellecFritzDice/README.md) | [Statement](https://github.com/aliromman/math/blob/b421be9d57deee245b872b3273f4b12012b51d83/conjectures/BellecFritzDice/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/b421be9d57deee245b872b3273f4b12012b51d83/conjectures/BellecFritzDice/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45889214125/job/140147431090) |
| [#91](https://github.com/aliromman/math/pull/91) | [Moving one vertex defeats the proposed cycle minimum at fixed diameter](https://github.com/aliromman/math/blob/9c312e688df9ee77721687e855745a5848bbc254/conjectures/SavchenkoDiameter/README.md) | [Statement](https://github.com/aliromman/math/blob/9c312e688df9ee77721687e855745a5848bbc254/conjectures/SavchenkoDiameter/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/9c312e688df9ee77721687e855745a5848bbc254/conjectures/SavchenkoDiameter/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45889748092/job/140149167512) |
| [#92](https://github.com/aliromman/math/pull/92) | [The mean accelerated Zeckendorf game lasts at most a cubic logarithm](https://github.com/aliromman/math/blob/ee8cbfbd1c807fe18bae3b5cf61cbe77681bcda2/conjectures/AcceleratedZeckendorf/README.md) | [Statement](https://github.com/aliromman/math/blob/ee8cbfbd1c807fe18bae3b5cf61cbe77681bcda2/conjectures/AcceleratedZeckendorf/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/ee8cbfbd1c807fe18bae3b5cf61cbe77681bcda2/conjectures/AcceleratedZeckendorf/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45891661743/job/140155559124) |
| [#93](https://github.com/aliromman/math/pull/93) | [A 13-gon gives a negative Ehrhart coefficient](https://github.com/aliromman/math/blob/0177b87d175b7efa56b45de1daed3820d9ca29e7/conjectures/PolygonEhrhart/README.md) | [Statement](https://github.com/aliromman/math/blob/0177b87d175b7efa56b45de1daed3820d9ca29e7/conjectures/PolygonEhrhart/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/0177b87d175b7efa56b45de1daed3820d9ca29e7/conjectures/PolygonEhrhart/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45892853426/job/140159502558) |
| [#94](https://github.com/aliromman/math/pull/94) | [Disjoint directed paths have negative correlation at fixed edge count](https://github.com/aliromman/math/blob/51891a1eb82efeb71619e2e572305193d6a5e3c3/conjectures/LeanderLinusson/README.md) | [Statement](https://github.com/aliromman/math/blob/51891a1eb82efeb71619e2e572305193d6a5e3c3/conjectures/LeanderLinusson/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/51891a1eb82efeb71619e2e572305193d6a5e3c3/conjectures/LeanderLinusson/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45893541142/job/140161760828) |
| [#95](https://github.com/aliromman/math/pull/95) | [The carousel minimizes six-cycles in every regular tournament](https://github.com/aliromman/math/blob/b43e4073bf4efbcd8ebb4dd5b5cad14aedeb1719/conjectures/SavchenkoSix/README.md) | [Statement](https://github.com/aliromman/math/blob/b43e4073bf4efbcd8ebb4dd5b5cad14aedeb1719/conjectures/SavchenkoSix/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/b43e4073bf4efbcd8ebb4dd5b5cad14aedeb1719/conjectures/SavchenkoSix/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45895978503/job/140169848072) |
| [#96](https://github.com/aliromman/math/pull/96) | [Optimal supports for limited independence occur in lexicographic order](https://github.com/aliromman/math/blob/9605d964b0a210747a6327acfae31c9954a9f2dd/conjectures/BekkOrder/README.md) | [Statement](https://github.com/aliromman/math/blob/9605d964b0a210747a6327acfae31c9954a9f2dd/conjectures/BekkOrder/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/9605d964b0a210747a6327acfae31c9954a9f2dd/conjectures/BekkOrder/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45894826922/job/140166037050) |
| [#97](https://github.com/aliromman/math/pull/97) | [Any two restricted partition functions with parts 1, 2 and a third part share infinitely many values](https://github.com/aliromman/math/blob/f485db71f1df4969aecd54340e9f04e394e0c6c8/conjectures/TengelyPartition/README.md) | [Statement](https://github.com/aliromman/math/blob/f485db71f1df4969aecd54340e9f04e394e0c6c8/conjectures/TengelyPartition/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/f485db71f1df4969aecd54340e9f04e394e0c6c8/conjectures/TengelyPartition/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45895424336/job/140167998767) |
| [#98](https://github.com/aliromman/math/pull/98) | [Twelve bits beat the first surviving bit on the binary erasure channel](https://github.com/aliromman/math/blob/b99c71128e0f8969003efcee27bc7b7c6f60ff93/conjectures/WeinbergerShayevitz/README.md) | [Statement](https://github.com/aliromman/math/blob/b99c71128e0f8969003efcee27bc7b7c6f60ff93/conjectures/WeinbergerShayevitz/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/b99c71128e0f8969003efcee27bc7b7c6f60ff93/conjectures/WeinbergerShayevitz/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45896252275/job/140170767447) |
| [#99](https://github.com/aliromman/math/pull/99) | [The Matrix width is positive recurrent and has a sharp stationary tail](https://github.com/aliromman/math/blob/22b332ce8a1f65777056682445fc6b6d0b57e16f/conjectures/MatrixWidth/README.md) | [Statement](https://github.com/aliromman/math/blob/22b332ce8a1f65777056682445fc6b6d0b57e16f/conjectures/MatrixWidth/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/22b332ce8a1f65777056682445fc6b6d0b57e16f/conjectures/MatrixWidth/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45896502306/job/140171594721) |
| [#100](https://github.com/aliromman/math/pull/100) | [The double gap in random two-sided chip dispersion is uniform](https://github.com/aliromman/math/blob/fe3a2de087662d296c0217a5f40519772feab8a2/conjectures/ChipShadow/README.md) | [Statement](https://github.com/aliromman/math/blob/fe3a2de087662d296c0217a5f40519772feab8a2/conjectures/ChipShadow/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/fe3a2de087662d296c0217a5f40519772feab8a2/conjectures/ChipShadow/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45896777104/job/140172511460) |
| [#101](https://github.com/aliromman/math/pull/101) | [Node reliability can cross the diagonal arbitrarily many times, even with two cut vertices](https://github.com/aliromman/math/blob/f306661116f4f5f001258fb026d26fce484d28f6/conjectures/BrownMolFixed/README.md) | [Statement](https://github.com/aliromman/math/blob/f306661116f4f5f001258fb026d26fce484d28f6/conjectures/BrownMolFixed/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/f306661116f4f5f001258fb026d26fce484d28f6/conjectures/BrownMolFixed/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45897357607/job/140174456256) |
| [#102](https://github.com/aliromman/math/pull/102) | [Undoing a card swap doubles the first correction to the stationary hitting time](https://github.com/aliromman/math/blob/902ad98160373a53b2c2368e8a5fa85d62514625/conjectures/AldousFillAdjacent/README.md) | [Statement](https://github.com/aliromman/math/blob/902ad98160373a53b2c2368e8a5fa85d62514625/conjectures/AldousFillAdjacent/Statement.lean) · [Proof](https://github.com/aliromman/math/blob/902ad98160373a53b2c2368e8a5fa85d62514625/conjectures/AldousFillAdjacent/Solution.lean) · [CI](https://github.com/aliromman/math/actions/runs/45897641071/job/140175394250) |
