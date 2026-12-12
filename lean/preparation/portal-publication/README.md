# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hughes’s Finite-to-Arbitrary Insertion Degree No-Gap Problem

## Original statement

    Fix an arbitrary finite alphabet $\Sigma$. Suppose the minimum positive insertion-degree spectrum is gap-free for every pair of finite languages over $\Sigma$. Must it then be gap-free for every pair of languages over the same alphabet?
    
    $$
    \begin{gathered}
    \Bigl[\forall A,B\subseteq\Sigma^*,\quad
      (|A|<\infty\ \land\ |B|<\infty)\ \Longrightarrow\ \operatorname{NoGap}(A,B)\Bigr]\\
    \Longrightarrow\
    \Bigl[\forall A,B\subseteq\Sigma^*,\quad \operatorname{NoGap}(A,B)\Bigr].
    \end{gathered}
    $$

## Source or original work

    Charles E. Hughes, Undecidability of Adjacent Equality for Insertion, Shuffle, and Crossover Language Operations, arXiv preprint, first version, 2026. Section Eleven, page ten, Problem Two, Finite-to-Arbitrary No-Gap.

## Definitions and assumptions

    A language is any subset of $\Sigma^*$, the set of finite words, including the empty word. For a positive integer $k$, define insertion of degree $k$ by
    
    $$
    \begin{aligned}
    \operatorname{Ins}_k(A,B)=\{\, &x_1y_1x_2y_2\cdots x_ky_kx_{k+1} \mid
     y_1\cdots y_k\in A,\quad x_1\cdots x_{k+1}\in B,\\
     &x_1,\ldots,x_{k+1},y_1,\ldots,y_k\in\Sigma^*\,\}.
    \end{aligned}
    $$
    
    Each factor may be empty. The shuffle of $A$ and $B$ is $\bigcup_{k\ge 1}\operatorname{Ins}_k(A,B)$. For each word $w$ in this shuffle, take the minimum over all positive degrees that produce $w$ from $A$ and $B$.
    
    $$
    d_{A,B}(w)=\min\{k\in\mathbb N\mid k\ge1,\ w\in\operatorname{Ins}_k(A,B)\},\qquad
    D(A,B)=\{d_{A,B}(w)\mid w\in \bigcup_{k\ge 1}\operatorname{Ins}_k(A,B)\}.
    $$
    
    The spectrum is gap-free when it contains every positive integer up to each of its elements.
    
    $$
    \operatorname{NoGap}(A,B)
    \quad\Longleftrightarrow\quad
    \forall r\in D(A,B),\ \forall q\in\mathbb{N},\
    1\le q\le r\ \Longrightarrow\ q\in D(A,B).
    $$

## Source attribution

Authors: Charles E. Hughes

Location: Section Eleven, page ten, Problem Two, Finite-to-Arbitrary No-Gap

Charles E. Hughes posed the finite-to-arbitrary insertion degree question explicitly in Problem Two and listed it again as the first item of his No-Gap Program.

Previous manuscript commit: `7854ad142f4ee177fd74734d1e4476e85dc9c01f`

## 中文题面

任取一个有限字母表 $\Sigma$。假设该字母表上每对有限语言的最小正插入度数谱都无间隙。是否可推出同一字母表上任意一对语言的度数谱都无间隙？

$$
\begin{gathered}
\Bigl[\forall A,B\subseteq\Sigma^*,\quad
  (|A|<\infty\ \land\ |B|<\infty)\ \Longrightarrow\ \operatorname{NoGap}(A,B)\Bigr]\\
\Longrightarrow\
\Bigl[\forall A,B\subseteq\Sigma^*,\quad \operatorname{NoGap}(A,B)\Bigr].
\end{gathered}
$$
