# Palomar submission packages

Each entry has one statement, one proof import and one Comparator configuration. The statement consists of the definitions from the pinned `Statement.lean` and the theorem type in `entries.toml`. Only the generated challenge has a proof placeholder. The solution imports the original proof from an exact Git revision. Its axiom allowlist comes from that result’s checked contract. Multiple entries share the same proof dependency and Lake manifest.

## Prepare and verify

Use Python 3.11 or later. Choose a commit that contains the selected proofs. The generator writes a new directory. Run the checks on Linux with the pinned Lean release, `bwrap` and the bundled `nanoda_bin` on `PATH`. Comparator needs working user and network namespaces. The first command checks that the user running Comparator can create the sandbox.

```sh
bwrap --unshare-net --ro-bind / / true
python3 research/palomar/prepare.py HEAD /tmp/palomar-math
cd /tmp/palomar-math
export PATH="$(lean --print-prefix)/bin:$PATH"
lake exe cache get
lake build @math/ResearchLint:shared
for config in Palomar/*/comparator.json; do
  lake comparator --config "$config" || exit 1
done
```

The initial entries are the split-matroid pair (#40) and the sharp boundary-triangle bound (#81). The collection also includes packages for monochromatic subset sums (#59), the printed zig-zag condition (#64), dual pairs in flag complexes (#114), and the signed-set equality cases (#116). To prepare another entry, add its exact theorem type, mathematical scope, prior work and review record to `entries.toml`. The source statement must stand on its own using the registry's permitted imports. Review the generated challenge against the original publication before running Comparator.

For a registry submission, commit the generated files and the manifest to a public wrapper revision. Select `Palomar/<group>/comparator.json` and `Palomar/<group>/formalization.yaml` at that exact revision. The metadata identifies the separate, immutable substantive proof revision. The registry runs its own mechanical checks and editorial review. Registration requires the maintainer’s approval. [Palomar submission rules](https://github.com/PalomarRegistry/PalomarPolicy/blob/5bd35cddcfc940532bb5f55e399d68b49b0986a5/CONTRIBUTING.md) · [Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/952cc3697b3f335c6cc0c21932e55ee92921dd35) · [Lean’s Comparator](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Check.lean)

## Independent Linux verification

The six packages use [the reviewed proof commit](https://github.com/aliromman/math/tree/d53df9f03b480b7c543e33337f47080985468048) and [the reviewed package definitions](https://github.com/aliromman/math/tree/8c0d821d3758beb752e82cc28a346d1f8e0419cd/research/palomar). The 30 generated files reproduced byte for byte. Their Git tree is `c0a7427f374a91ec61f7e1a725afbc17d74456c6`. To reproduce that tree from the public repository, run these commands in a new directory.

```sh
git clone --quiet https://github.com/aliromman/math.git math
git -C math checkout --quiet 8c0d821d3758beb752e82cc28a346d1f8e0419cd
python3 math/research/palomar/prepare.py d53df9f03b480b7c543e33337f47080985468048 packages
git -C packages init --quiet
git -C packages add .
git -C packages write-tree
```

On Linux aarch64, the release Comparator built both sides of each entry from source. It compared their declarations and axiom lists. NanoDa and the default Lean kernel accepted all six. For the separate replay we exported each solution with the declaration list from the pinned registry verifier, then ran `con-ron --jobs=2 --verified solution.ndjson`. The table gives the number accepted and the SHA-256 of that export. The registry source checks covered all 688 Lean files in the substantive checkout and twelve wrapper files. Each transitive challenge import matched a pinned dependency or the release toolchain. In the negative control, replacing the assertion in #114 by `True` under the same theorem name made Comparator reject the genuine solution. [Registry verifier and export target order](https://github.com/PalomarRegistry/PalomarSubmission/blob/952cc3697b3f335c6cc0c21932e55ee92921dd35/scripts/verify_submission.py#L5387)

| PR | Compared theorem | Declarations accepted by con-ron | SHA-256 of the solution export |
| --- | --- | ---: | --- |
| [#40](https://github.com/aliromman/math/pull/40) | `SplitMatroidFlags.resolution` | 16,091 | `9fe8bd886bd5668deac3c9cfcd7db612eee3bd3f51cb91a0ca1ab493260c54c3` |
| [#59](https://github.com/aliromman/math/pull/59) | `CFPLogDensity.resolution` | 40,963 | `1d0d85a2938e451bf7a4d41acda572c07be7ee94e19de48b393ad600c41f0db3` |
| [#64](https://github.com/aliromman/math/pull/64) | `PolyominoPrimality.resolution` | 5,659 | `78682009b992e0220221c15cf32a28de2425d5c7df1c90dd7fdf2e0816aebe1e` |
| [#81](https://github.com/aliromman/math/pull/81) | `ErdosPurdyStraus.resolution` | 47,040 | `3eba0a450f6bc7674a4988c1ccf12098602487ba2d6a06b1a6154cc9c9313c81` |
| [#114](https://github.com/aliromman/math/pull/114) | `OlarteSantosSpreerStump.not_conjecture` | 3,450 | `4573787c60a99dbc34ba700329fc2bb380cc0d62e31103f0ccb1d37abf023f00` |
| [#116](https://github.com/aliromman/math/pull/116) | `BorgSignedSets.signed_sets` | 8,960 | `aa1055b3fc58f6fe3b25dbe917f933e76cd2639b663b0ecb1db8dcc28cd43004` |
