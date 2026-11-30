# Cofinite submonoids of the Dehornoy positive cone

Roland Bacher asked whether the monoid of Dehornoy-positive braids, with the identity included, has finitely many submonoids with a given number of gaps. The answer is yes for every braid group \(B_n\). The same argument applies to the nonnegative cone of any left-ordered group. [Original question](https://mathoverflow.net/questions/397528/finiteness-of-almost-maximal-submonoids-in-positive-braids)

**Theorem.** Write \(P=\{x\in G:1\le x\}\) for the nonnegative cone of a left-ordered group \(G\). There are at most \(\binom{2g-1}{g}\) submonoids \(S\subseteq P\) with \(|P\setminus S|=g>0\). For \(g=0\) there is one.

Let \(A=P\setminus S\). For a gap \(x\in A\) and any \(y\in[1,x]\), left invariance gives \(y^{-1}x\in P\). If \(y\in S\), then \(y^{-1}x\in A\), since their product is \(x\). Thus
\[
[1,x]\ \subseteq\ A\ \cup\ \{xz^{-1}:z\in A\}.
\]
In particular, \([1,x]\) contains at most \(2g\) elements. In a linear order, the map taking \(x>1\) to the finite size of \([1,x]\) is strictly increasing wherever defined. It follows that every gap belongs to the same set of at most \(2g-1\) candidates, with ranks \(2,\dots,2g\). Since \(S=P\setminus A\), choosing \(g\) gaps gives the claimed upper bound.

For the Dehornoy order, the least strictly positive braid is \(a=\sigma_{n-1}\). More precisely, the count is exactly the number of numerical semigroups of genus \(g\). To see this, use left invariance and the minimality of \(a\) to show by induction that
\[
[1,a^N]=\{1,a,\ldots,a^N\}.
\]
Indeed, if \(1<x\le a^N\), then \(1\le a^{-1}x\le a^{N-1}\). Any element with a finite initial interval is a power of \(a\): every element above all those powers has an infinite initial interval. Accordingly all gaps occur among the powers. The sharper bound above puts them among \(a,\dots,a^{2g-1}\). [Dehornoy order and its least positive element, Clay, Proposition 5.7](https://ems.press/content/serial-article-files/29555)

Restriction along \(k\mapsto a^k\) takes \(S\) to a numerical semigroup. Conversely, extend a numerical semigroup by including all the non-powers in \(P\). This gives a submonoid because \(xy=a^N\) with \(x,y\in P\) implies \(1\le x\le a^N\), so \(x=a^i\) and \(y=a^{N-i}\). These constructions are inverse and preserve the number of gaps.

[PositiveConeBound.lean](PositiveConeBound.lean) proves the general finiteness and binomial bound in Lean 4.33.1 with the project's pinned Mathlib. The axiom audit reports `propext`, `Classical.choice` and `Quot.sound`. The braid specialization and the exact-count refinement are justified above using the established properties of the Dehornoy order.