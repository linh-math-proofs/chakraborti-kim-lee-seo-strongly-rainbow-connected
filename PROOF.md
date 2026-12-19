# Strongly rainbow-connected tournament systems without a transversal Hamilton cycle

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/chakraborti-kim-lee-seo-strongly-rainbow-connected>
- **Source problem:** arXiv:2307.00912
- **Zenodo Archive:** Concept DOI <https://doi.org/10.5281/zenodo.24962957> · Version 1 DOI <https://doi.org/10.5281/zenodo.24962958>
- **Canonical files:** [`NOTE.pdf`](NOTE.pdf) · [`NOTE.tex`](NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

In Section~5 of *Hamilton transversals in tournaments* (*Combinatorica* 44(6), 2024; arXiv:2307.00912), Chakraborti, Kim, Lee, and Seo conjectured that for every sufficiently large $n$, every strongly rainbow-connected color-indexed family of $n$ tournaments on $n$ vertices (allowing repeated orientations) has a transversal Hamilton cycle. We disprove this conjecture by constructing, for every $n \ge 7$, a strongly rainbow-connected color-indexed family of $n$ tournaments on $n$ vertices (with repeated orientations) that has no transversal Hamilton cycle. In addition to the self-contained proof below, the disproof is machine-checked in Lean~4 using only standard axioms (archived at <https://github.com/linh-math-proofs/chakraborti-kim-lee-seo-strongly-rainbow-connected>).

## Statement

A *tournament* on a vertex set $V$ is an orientation of the complete graph on $V$; we write $u \to w$ to denote an arc. Let $\mathbf{T} = (T_1,\dots,T_n)$ be a family of tournaments on the same set $V$ with $|V| = n$; the $T_i$ need not be distinct, and we call $c$ the *color* of $T_c$. A *rainbow directed path* from $x$ to $y$ is a directed path $x = u_0, u_1, \dots, u_\ell = y$ such that the vertices $u_0,\dots,u_\ell$ are distinct and the colors $c_1,\dots,c_\ell$ are pairwise distinct with $u_{j-1} \to u_j$ in $T_{c_j}$ for all $j$. The family $\mathbf{T}$ is *strongly rainbow-connected* if for every pair $x \ne y$ of vertices there is a rainbow directed path from $x$ to $y$ \cite[Section~5]{CKLS24}. A *transversal Hamilton cycle* in $\mathbf{T}$ is a Hamilton cycle that uses exactly one arc in each tournament; more precisely, there is an ordering $v_0,\dots,v_{n-1}$ of $V$ and a bijection $i \mapsto c_i$ from $\mathbb{Z}_n$ to the color set such that $v_i \to v_{i+1}$ in $T_{c_i}$ for all $i \in \mathbb{Z}_n$. Any family with a transversal Hamilton cycle is clearly strongly rainbow-connected. It was conjectured in \cite[Section~5]{CKLS24} that for sufficiently large $n$ every strongly rainbow-connected family has a transversal Hamilton cycle.

**Theorem.** 
For every $n \ge 7$ there is a collection $\mathbf{T}^{(n)}$ of $n$ tournaments on $[n] = \{1,\dots,n\}$ that is strongly rainbow-connected and has no transversal Hamilton cycle. In particular the conjecture of \cite[Section~5]{CKLS24} is false for every threshold $N_0$.

*Overview.* We place the vertices in layers and ensure that each tournament is transitive apart from a few ``rising'' arcs. Two rainbow spanning paths ensure strong rainbow-connectivity. Any transversal Hamilton cycle must travel upward between consecutive layers, so its $k$ rising arcs use exactly the $k$ bridge colors. The cycle must thus take one of two rigid cyclic forms, each of which contains three cycle arcs that can only be colored by two colors.

## The construction

Fix $n \ge 7$ and put $k := n-4 \ge 3$. Define layers
\[
V_0 = \{1,2\},\quad V_1 = \{3,4\},\quad V_r = \{r+3\}\ (2 \le r \le k-1),\quad V_k = \{n-1,n\},
\]
and let $\lam(m) = r$ for $m \in V_r$; thus $\lam(m) = m-3$ for $5 \le m \le n-2$, and $\lam$ is non-decreasing in $m$. For each color $c \in [n]$ choose a set $U_c$ of pairs $(u,w)$ with $u<w$:
\begin{align*}
U_1 = U_2 &= \emptyset, & U_3 = U_4 &= \{(1,2),(3,4),(n-1,n)\},\\
U_5 &= \{(2,3),\,(n-2,n)\}, & U_6 &= \{(1,4),\,(4,5)\},\\
U_7 &= \{(3,5),\,(5,6)\}, & U_c &= \{(c-3,c-2),\,(c-2,c-1)\}\quad(8 \le c \le n).
\end{align*}
The tournament $T_c$ has $u \to w$ for $(u,w) \in U_c$, has $w \to u$ for the other pairs $u<w$ with $(u,w) \notin U_c$ (the *descending* arcs), and nothing else. Every unordered pair gets exactly one orientation, so each $T_c$ is a tournament. The colors $1,2,3,4$ are *ordinary* and the colors $5,\dots,n$ ($k$ of them) are *bridge* colors. Call an arc $u \to w$ *rising* if $\lam(w) > \lam(u)$.

**Lemma.** 
In every $T_c$:

- every arc $u \to w$ has $\lam(w) \le \lam(u)+1$;

- every rising arc has bridge color; a rising arc from $V_r$ to $V_{r+1}$ ($0 \le r \le k-1$) has color $c$ with $c-5 \in \{r,\; (r+1) \bmod k\}$; and for each such $c$ there is exactly one such arc in $T_c$. In particular the rising arcs from $V_0$ are $2 \to 3$ (color $5$) and $1 \to 4$ (color $6$), from $V_1$ are $4 \to 5$ (color $6$) and $3 \to 5$ (color $7$), and from $V_{k-1}$ are $(n-2) \to (n-1)$ (color $n$) and $(n-2) \to n$ (color $5$);

- the arc between $1$ and $2$ is $1 \to 2$ in $T_3,T_4$ and $2 \to 1$ in all other $T_c$; likewise for $\{3,4\}$ and $\{n-1,n\}$.

**Proof.** 
Descending arcs satisfy $\lam(w) \le \lam(u)$ since $\lam$ is non-decreasing. The pairs in $U_c$ are $\{1,2\},\{3,4\},\{n-1,n\}$ (within a layer) for $c \in \{3,4\}$; and for $c \ge 5$ they lie between consecutive layers: $(2,3)$ goes $V_0 \to V_1$; $(n-2,n)$ goes $V_{k-1} \to V_k$; $(1,4)$ goes $V_0 \to V_1$; $(4,5)$ goes $V_1 \to V_2$; $(3,5)$ goes $V_1 \to V_2$; $(5,6)$ goes $V_2 \to V_3$; and for $8 \le c \le n$, with $s = c-5 \in [3,k-1]$, $(s+2,s+3)$ goes $V_{s-1} \to V_s$ and $(s+3,s+4)$ goes $V_s \to V_{s+1}$ (here $\lam(s+4) = s+1$ also when $s+4 = n-1$). This gives (a) and the first claim of (b). The two rising arcs of $T_c$, $c = 5+s$, go from $V_s$ and from $V_{s-1}$ (indices mod $k$, with $V_{-1}$ read as $V_{k-1}$), which are different layers, and every pair $(r, s)$ with $s \in \{r, r+1\}$ mod $k$ is listed; this gives the rest of (b). Part (c) is immediate from the definition of $U_c$.

## Strong rainbow-connectivity

**Lemma.** 
$\mathbf{T}^{(n)}$ is strongly rainbow-connected for every $n \ge 7$.

**Proof.** 
Contiguous subpaths of rainbow paths are rainbow paths. Let $x \ne y$.

*Case $y < x$.* Since $U_1 = \emptyset$, $x \to y$ in $T_1$.

*Case $(x,y) = (1,2)$.* $1 \to 2$ in $T_3$.

*Case $2 \le x < y$.* Consider the path on $2,3,\dots,n$
\[
P_1:\quad 2 \xrightarrow{\,5\,} 3 \xrightarrow{\,3\,} 4 \xrightarrow{\,6\,} 5 \xrightarrow{\,7\,} 6 \xrightarrow{\,8\,} \cdots \xrightarrow{\,n\,} (n-1) \xrightarrow{\,4\,} n,
\]
that is, $2 \to 3$ in $T_5$, $3 \to 4$ in $T_3$, $j \to j+1$ in $T_{j+2}$ for $4 \le j \le n-2$, and $(n-1) \to n$ in $T_4$. All arcs are present by the definition of the $U_c$, and the colors $5,3,6,7,\dots,n,4$ are pairwise distinct. The subpath from $x$ to $y$ works.

*Case $x = 1$, $y \ge 3$.* Consider the path $P_2$ given by $1 \to 4$ in $T_6$, $4 \to 3$ in $T_1$, $3 \to 5$ in $T_7$, then $m \to m+1$ in $T_{m+3}$ for $5 \le m \le n-3$, then $(n-2) \to n$ in $T_5$, and finally $n \to n-1$ in $T_2$, i.e.
\[
P_2:\quad 1 \xrightarrow{\,6\,} 4 \xrightarrow{\,1\,} 3 \xrightarrow{\,7\,} 5 \xrightarrow{\,8\,} 6 \xrightarrow{\,9\,} \cdots \xrightarrow{\,n\,} (n-2) \xrightarrow{\,5\,} n \xrightarrow{\,2\,} (n-1)
\]
(for $n = 7$ the middle segment is empty and $P_2 = 1,4,3,5,7,6$). The arcs are present by definition, the vertices $1,4,3,5,6,\dots,n-2,n,n-1$ are pairwise distinct and cover $[n] \setminus \{2\}$, and the colors $6,1,7,8,\dots,n,5,2$ are pairwise distinct. The prefix of $P_2$ ending at $y$ works for every $y \in [n]\setminus\{1,2\}$.

## No transversal Hamilton cycle

**Lemma.** 
For $n \ge 7$, $\mathbf{T}^{(n)}$ has no transversal Hamilton cycle.

**Proof.** 
Suppose $v_0,\dots,v_{n-1}$ and $i \mapsto c_i$ form a transversal Hamilton cycle (indices mod $n$); write $\lam_i = \lam(v_i)$. By Lemma~(lem:arcs)(a), $\lam_{i+1} \le \lam_i + 1$.

*Step 1: crossing steps.* The cycle visits a vertex of $V_0$ and a vertex of $V_k$. For $r \in \{0,\dots,k-1\}$, walking from the former to the latter, the first step $i_r$ after which $\lam$ exceeds $r$ has $\lam_{i_r} = r$ and $\lam_{i_r+1} = r+1$. These $k$ indices are distinct. By Lemma~(lem:arcs)(b), $c_{i_r}$ is a bridge color with $g(r) := c_{i_r} - 5 \in \{r, r+1\} \bmod k$. Since $c$ is injective, $g\colon \mathbb{Z}_k \to \mathbb{Z}_k$ is injective, hence bijective.

*Step 2: exhaustion and dichotomy.* The $k$ colors $c_{i_r}$ are all of the $k$ bridge colors, so every other step of the cycle has an ordinary color. As rising arcs have bridge colors, no other step is rising: *$i_r$ is the only step with $\lam_i = r$ and $\lam_{i+1* > r$, and every other step satisfies $\lam_{i+1} \le \lam_i$.} Moreover, if $g(r_0) = r_0 + 1$ for some $r_0$, injectivity of $g$ forces $g(r_0+1) \ne r_0+1$, hence $g(r_0+1) = r_0+2$, and inductively $g(r) = r+1$ for all $r \in \mathbb{Z}_k$. Hence either $g(r) = r$ for all $r$ (Case~I) or $g(r) = r+1$ for all $r$ (Case~II). Since $k \ge 3$, the indices $i_0, i_1, i_{k-1}$ are distinct, and by Lemma~(lem:arcs)(b) the corresponding steps are:
\begin{center}
\begin{tabular}{lccc}
 & $i_0$ & $i_1$ & $i_{k-1}$\\ \hline
Case I & $2 \to 3$ (color $5$) & $4 \to 5$ (color $6$) & $(n-2) \to (n-1)$ (color $n$)\\
Case II & $1 \to 4$ (color $6$) & $3 \to 5$ (color $7$) & $(n-2) \to n$ (color $5$)
\end{tabular}
\end{center}

*Case I.* Here $v_{i_0} = 2$ and $v_{i_0+1} = 3$; let $a$ be the index with $v_a = 1$, so that $v_{a+1} = 2$ by the first item below.

- The vertex $1$ is not the tail of $i_0$ (which is $2$), so by Step~2 its successor lies in $V_0 \setminus \{1\} = \{2\}$: the cycle contains $1 \to 2$, which by Lemma~(lem:arcs)(c) has color in $\{3,4\}$.

- Vertex $3$ is not the tail of $i_1$ (which is $4$), so its successor lies in $\{\lam \le 1\} \setminus \{3\} = \{1,2,4\}$. It is not $2 = v_{i_0}$, which would close a cycle of length $2$; it is not $1 = v_a$, which would close the cycle $v_a, v_{i_0}, v_{i_0+1}$ of length $3 < n$. So the successor is $4$: the cycle contains $3 \to 4$, with color in $\{3,4\}$.

- The predecessor $u$ of $n$ cannot have $\lam(u) \le k-1$: that would be a rising step from $V_{k-1}$ to $V_k$, which must be $i_{k-1}$, whose head is $n-1 \ne n$. So $u \in V_k \setminus \{n\} = \{n-1\}$: the cycle contains $(n-1) \to n$, with color in $\{3,4\}$.

These three steps have distinct tails $1,3,n-1$, hence are distinct steps of the cycle with three distinct colors, all in $\{3,4\}$: a contradiction.

*Case II.* Here $v_{i_0} = 1$ and $v_{i_0+1} = 4$; let $a$ be the index with $v_a = 2$, so that $v_{a+1} = 1$ by the first item below.

- The vertex $2$ is not the tail of $i_0$ (which is $1$), so its successor lies in $V_0 \setminus \{2\} = \{1\}$: the cycle contains $2 \to 1$. This step is not rising and so has an ordinary color (Step~2), and by Lemma~(lem:arcs)(c) it is not in $\{3,4\}$; so its color is in $\{1,2\}$.

- The vertex $4$ is not the tail of $i_1$ (which is $3$), so its successor lies in $\{1,2,3\}$. It is not $1 = v_{i_0}$ (a cycle of length $2$), and not $2 = v_a$ (the cycle $v_a, v_{i_0}, v_{i_0+1}$ of length $3 < n$). So it is $3$: the cycle contains $4 \to 3$, with color in $\{1,2\}$ by the same argument.

- The predecessor $u$ of $n-1$ cannot have $\lam(u) \le k-1$, since that would be $i_{k-1}$, whose head is $n \ne n-1$. So $u = n$: the cycle contains $n \to n-1$, with color in $\{1,2\}$.

The three steps have distinct tails $2,4,n$, so three distinct colors in $\{1,2\}$: a contradiction.

**Proof (Proof of Theorem~(thm:main)).** 
Combine Lemmas~(lem:src) and~(lem:nohc). Since $n \ge 7$ is arbitrary, no threshold $N_0$ makes the conjecture of \cite[Section~5]{CKLS24} true.

## Verification and Acknowledgments

The large language models Google Gemini 4 (Carbon, Neon) and Anthropic Claude (Fable 5.2, Opus 5.5), computational search scripts, and the Lean 4 proof assistant were used in developing, formally verifying, and preparing this note. The main theorem is machine-checked in Lean 4 using only standard axioms; the formalization and verification scripts are publicly archived at <https://github.com/linh-math-proofs/chakraborti-kim-lee-seo-strongly-rainbow-connected>.

## References

- **[CKLS24]** D.~Chakraborti, J.~Kim, H.~Lee, and J.~Seo,
*Hamilton transversals in tournaments*,
Combinatorica **44**(6) (2024), 1381--1400 (`arXiv:2307.00912`).
