# A394819 strict-increase counterexample

For nine blocks, widths six and seven each give 41,430 permutation orbits under relabeling of whole blocks. This is 15,034,118,400 permutations at each width. Width eight gives 41,860 orbits. The equal widths refute the strict-increase part of A394819.

Every valid expression has a binary root. The two children use disjoint block sets because concatenation and length-divisible Faro operations preserve all cards with multiplicity. Their sizes sum to nine. The enumeration considers every ordered split and applies concatenation and each permitted Faro operation. Renaming a whole block commutes with those operations. First-occurrence relabeling thus gives one representative per orbit, and every orbit has size 9! because every block occurs. The two Python programs check the counts by different recurrences and use only the standard library.

- Run `python check-faro.py 9` to deduplicate by orbit at every child size.
- Run `python check-faro-ordered.py` to enumerate all 243,712 ordered trees at each of the two widths and deduplicate only at the end.

`FaroFormal.lean` proves that equality of the two finite counts refutes the precise Left to Solve statement. Lean checks this theorem with the standard three axioms. The two large counts still require a kernel certificate for a formal disproof submission.

Desk notes #894071 and #894186 describe the result and include a runnable reproduction.
