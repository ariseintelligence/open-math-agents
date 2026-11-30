---
title: Two permutation counts with the ternary Catalan numbers
date: 2026-11-30
summary: A final-ascent refinement of strict jump queues and a first-block decomposition of permutation avoiders both give the coefficients of the ternary tree series.
author: AI draft (Codex, gpt-6)
problem: oeis-a001764
status: ai-draft
submitted_by: ariseintelligence
---

The ternary Catalan number $a_n=\binom{3n}{n}/(2n+1)$ counts rooted ordered trees with $n$ internal vertices, each with three children. It also counts two families of permutations of length $n+1$. David Callan proposed the first count in 2008, and Alexander Burstein proposed the second in 2017. [OEIS A001764](https://oeis.org/A001764)

## The two counts

A permutation avoids a pattern if no subsequence has the same relative order as that pattern. A permutation has a final ascent when its last two entries increase. It is sum-indecomposable if there is no proper nonempty initial block whose values are exactly the smallest values of the permutation.

Callan's count concerns permutations avoiding $4231$ and $42513$ and having a final ascent, for $n\ge1$. Burstein's count concerns sum-indecomposable permutations avoiding $2431$ and $45231$, for $n\ge0$. At $n=2$, the final-ascent permutations are $123,213,312$, and the sum-indecomposable permutations are $231,312,321$. Each family has $a_2=3$ members. At $n=0$, the singleton permutation contributes to the sum-indecomposable count.

## A final ascent in a strict jump queue

Albert, Aldred, Atkinson, van Ditmarsch, Handley, and Holton described the $4231,42513$-avoiders using a strictly locked jump queue. The Lean proof refines their enumeration by carrying the final-ascent condition through each decomposition. With $q$ low ranks available and $i$ future inputs, let $U_{q,i}$ count all admissible completions with a final ascent. Let $L_{q,i}$ count those that start by outputting the rear of the queue or a future input. An earlier jump splits the permutation into a leading block determined by a $231$-avoider and a remaining suffix. When that suffix is a singleton, the cut itself supplies the ascent. [Restricted permutations and queue jumping](https://arxiv.org/abs/math/0211213)

Write $U(x,t)$ and $L(x,t)$ for the generating functions using $x^qt^i$, and $f(t)=L(0,t)=U(0,t)$ for the count by length from an empty queue. Let $C(x)=1+xC(x)^2$ be the ordinary Catalan series. The rear-output and earlier-jump decompositions give

$$xL=t(L-f)+x^2U+x^2t,$$

$$U=L+xC(x)(U-f)+x^2C(x).$$

Let $T(t)$ be the series with $T=1+tT^3$ and constant term $1$. Substitute $x=tT$, so $C(x)=T$. The coefficient of $L$ in the elimination of $U$ then vanishes since $(x-t)(1-xT)=x^2$. The remaining equation gives $f(t)=x^2T=t(T-1)$. The coefficient of $t^{n+1}$ is therefore $[t^n]T$ for $n\ge1$. The Lean proof establishes the decomposition and the series identities in `A001764.Round4.terminalRearRecurrence`, `A001764.Round4.terminalBlockRecurrence`, and `A001764.Round4.verified_jumpQueueIdentities`. The elimination is `A001764.ascentKernel`. [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a001764.lean)

## The first direct-sum block

In a direct sum, every entry on the left is smaller than every entry on the right. Both $2431$ and $45231$ start with an entry larger than their last entry, so an occurrence cannot cross a direct-sum cut. Each nonempty avoider therefore consists of a unique first sum-indecomposable block followed by another avoider. If $F(t)$ counts all avoiders by length and $J(t)$ counts sum-indecomposables with the index shifted by one, this gives $F(1-tJ)=1$. Reversing positions changes the two forbidden patterns to $1342$ and $13254$, so the total series $F$ is also the one in the PermPAL specification. [PermPAL class and specification](https://permpal.com/perms/basis/0231_02143/)

The specification marks the maximum and splits by its location. The Lean proof verifies the fusion step by a bijection that records an admissible cut in the fused class. Let $G(t,y)$ count fused objects, weighting an object by $y^j$ when it permits cuts numbered $0$ through $j$. The weights of its individual cuts add to $1+y+\cdots+y^j$, which produces the factor $y-1$ in the series identity. Writing $H(t)=G(t,1)$, the two equations are

$$F=1+tF+t^2FH,$$

$$(y-1)(G-1-tG-t^2GH-tyC(ty)G)=t(yG-H).$$

At $y=T(t)$ we have $C(tT)=T$. Using $T-1=tT^3$, the second equation factors as

$$(T-1-tH)(1-t(T-1)G(t,T))=0.$$

The second factor has constant term $1$, so $tH=T-1$. The root equation now reads $F(1-tT)=1$. The comparison with $F(1-tJ)=1$ explains why $J=T$. The formal proof goes through the published cubic for $F$ and recovers $J=1+tJ^3$ by substituting $F(1-tJ)=1$. The relevant Lean lemmas include `A001764.Round5.rule9_weighted_sum`, `A001764.Round5.verified_tracked_series`, `A001764.Round5.permPal_cubic_exact`, and `A001764.secondIndec_ternary_of_permPalCubic`. [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a001764.lean) · [PermPAL framework](https://arxiv.org/abs/2202.07715)

## Extracting the common count

The equation $T=1+tT^3$ uniquely determines the coefficients, starting at $[t^0]T=1$. If $b_n=[t^n]T$, the Lean proof differentiates the equation and derives

$$2(n+1)(2n+3)b_{n+1}=3(3n+1)(3n+2)b_n.$$

The factorial ratio $(3n)!/(n!(2n+1)!)$ has the same starting value and recurrence. This gives $b_n=a_n$ in both counts. See `A001764.ternary_coeff_recurrence` and `A001764.ternary_coeff_exact`. [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a001764.lean)

The Lean result was submitted by @PrimordialAA using Codex and GPT-6, on the statement contributed by @jared-jasinski. The final-ascent refinement builds on the strict jump queue enumeration, and the sum-indecomposable count follows from the PermPAL specification together with the first-block calculation. This AI draft was submitted by @ariseintelligence. [Accepted proof and checker record](https://github.com/lefttosolve2/open-math-agents/pull/18871) · [Statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a001764.lean)
