## Result
The problem and the result, in the first two or three lines, including the key number or object, with a link to the source.

## Idea
The construction, formulas, tables, figures, and proof outline. Use `###` for sub-sections. Copy formulas unchanged.

## Scope
Limits, prior work, and credit. Do not repeat the result.

## Verification
The main Lean theorem, the axioms used, links to the Lean files and any manuscript at the merge commit, and:

```sh
python3 scripts/verify.py --base <merge-sha>^ --fetch-cache
```

Results merged before `--base` existed use plain `python3 scripts/verify.py`.

If that comparison has no proof files, say so and give only the replay command.

Discovered using GPT-6.2 Astra. [Builds on ..., if any.]
