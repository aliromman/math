# Research instructions

Seek original proofs or counterexamples to published mathematical conjectures.
Prefer short arguments that explain why a conjecture holds or fails.

## Research

- Select a conjecture from an identifiable academic source. Read its definitions,
  scope, and hypotheses. Check the literature for earlier solutions.
- Consider any field. Give priority to tractable problems in graph theory,
  combinatorics, and polynomial inequalities. Look for overlooked structure
  and questions with little computational exploration.
- Keep screening brief. Spend most of the research budget on solving.
  Combine exact computation and mathematical arguments. Use independent
  researchers when they can make progress on distinct approaches.
- Start with one conjecture. Change targets when further work has poor prospects.
  Seek additional discoveries within the available budget.
- Reduce witnesses when possible. Keep a research ledger with the source,
  approach, outcome, useful failed attempts, and exact search bounds.
  Keep raw transcripts and large search outputs out of version control.

## Verification

- Give the exact conjecture its own Lean statement. Preserve every hypothesis,
  quantifier, convention, and uniqueness condition in the source.
- Prove that statement or its negation in a separate module. Give a
  mathematical argument that a reader can check independently.
- Use the latest stable Lean release and compatible Mathlib release. Pin
  the toolchain and dependencies. Build from a clean checkout. Follow the
  instructions for [scoped pull request checks](README.md#scoped-pull-request-checks)
  and [full verification](README.md#full-verification) to build the proofs,
  replay them in the kernel, and check their transitive axioms.
- Exclude proof placeholders, circular arguments, and unjustified axioms.
  Have an independent agent challenge the mathematical argument and its
  translation into Lean. Resolve findings and repeat verification after
  substantive changes.
- State the limits of computations and partial results. Claim a solution
  only after the proof, independent audit, and CI checks pass.

## Publication

- Preserve the scaffold commit on `main`. Start one branch from `main` and
  one draft pull request per conjecture. Add later work to the same pull
  request. Leave merging to the maintainer or an explicitly authorized reviewer.
- Keep the original source reference, statement, argument, and formal proof
  together under `conjectures/`. Share definitions and lemmas when several
  results use them. Document the significance, the prior-art search, and the
  reproduction commands.
- Update the README catalogue with links to the note, proof, and pull request.
- Keep the GitHub pull request title, the result README, and the root catalogue
  consistent. Correct titles on already-merged pull requests as needed. Cite
  paper-local numbers with the paper. Use an external catalogue number only
  after you verify that its statement matches.
- Review the diff and its author and committer metadata before pushing.
  Exclude credentials, private contact details, machine paths, and raw logs.
  Add infrastructure only when the research or its verification requires it.

## Claims and scope

- Every claim in a title, README row, note, or PR description must match a
  Lean theorem that proves exactly that claim. If Lean proves less, the text
  says less.
- Before claiming novelty, search the source's own examples and theorems,
  forward citations, later papers, and problem catalogs (erdosproblems.com,
  the Open Problems Catalog, OEIS, arXiv). If you cannot rule out prior work,
  say what was searched instead of "no earlier example".
- If a known example already refutes a conjecture, the result is an extension,
  not a disproof. If the work formalizes someone else's result, the title says
  so. Credit earlier partial results by name.
- Check whether a conjecture is universal before titling a single case as its
  disproof, and whether the source's own theorems already imply the claim.
- Verify authors' names, titles, affiliations, and publication status (preprint
  vs published) from primary sources.
- Outside feedback: record only what was actually confirmed, as "private
  communication" with the person's permission. Never quote private email.
- When a source lemma is false, check whether results that depend on it still
  hold, and say so.

## Writing and formatting

- Titles start with "Proof of", "Disproof of", or "Solution to", followed by
  the problem's established name. If it has no standard name, use "[Author]'s
  [year] [topic] conjecture" (e.g. "Disproof of Hwang's 2001 permanent
  conjecture"). Use different wording only when that default would be false
  or misleading. A special case or extension names the case, as in "Proof of
  the odd-index case of X's conjecture". A pure formalization is "Formalization
  of X's theorem". A correction is "Proof of a corrected form of X's
  conjecture".
- The result type (Proved, Disproved, Answered, Extension, Formalization,
  Correction, or Partial) goes in the README status column and the Scope
  section, not in the title.
- PR descriptions fully explain the result to someone who opens the pull
  request. Follow the headings in `.github/pull_request_template.md`. There
  is no length limit. Result states the problem and the result in the first
  two or three lines, including the key number or object. Idea keeps the
  construction, formulas, tables, figures, and proof outline. Sub-sections
  under Idea use `###`. Copy formulas unchanged. Scope covers limits, prior
  work, and credit, and does not repeat the result. Verification names the
  main theorem and its axioms, links the Lean files and any manuscript at
  the merge commit, and gives
  `python3 scripts/verify.py --base <merge-sha>^ --fetch-cache`. Results
  merged before `--base` existed use plain `python3 scripts/verify.py`.
  If that comparison has no proof files, say so and give only the replay
  command.
  Keep an independent-review section only when it adds a check not already
  in the description.
- Math: use GitHub-compatible LaTeX (`$...$` inline, `$$...$$` display) and
  check that it renders on GitHub. Keep notation consistent between the note,
  the description, and the Lean statement.
- Attribution: "Discovered using GPT-6.2 Astra", plus anyone whose work the
  result builds on.
- No time, token, or compute accounting anywhere.
- No open drafts or in-progress work on main.
