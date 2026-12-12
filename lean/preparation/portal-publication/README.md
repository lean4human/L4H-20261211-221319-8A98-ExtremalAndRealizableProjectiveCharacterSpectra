# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Extremal sizes and realizable character spectra of finite projective systems

## Original statement

    Determine $L_r(n,k,q)$ in the intermediate range $2^{k-r+1}\le n-r+1$ and $n<\nu_r(k,q)$, especially when $1<r<k-1$. More generally, for any parameters in the stated domain and any finite set $S\subseteq\mathbb Z$, characterize when $\Sigma_r(M)=S$ for a spanning multiset $M$ with $|M|\le n$.
    
    The Lean target uses the following explicit coefficient formula for the value and the realizability criterion. Let $\mathcal H$ be the set of hyperplanes of $V$. For $T\subseteq\mathcal H$, define $B_T$ and $G$ over the integers with variables $x_U$ indexed by $U\in\mathcal F_r$.
    $$
    B_T(\mathbf x)=
    \sum_{\substack{P\in\Pi\\ P\subseteq H\ \text{for every }H\in T}}
    \prod_{\substack{U\in\mathcal F_r\\ P\subseteq U}}x_U,
    \qquad
    G(\mathbf x)=\sum_{T\subseteq\mathcal H}(-1)^{|T|}\sum_{m=0}^{n}B_T(\mathbf x)^m.
    $$
    For each $a\colon\mathcal F_r\to\{0,\ldots,n\}$, let $I(a)=\{a(U):U\in\mathcal F_r\}$ and $C(a)=[\prod_{U\in\mathcal F_r}x_U^{a(U)}]G(\mathbf x)$, where brackets extract the coefficient of the indicated monomial.
    
    Prove the exact value formula in the intermediate range and the realizability criterion throughout the stated domain.
    $$
    L_r(n,k,q)=\sum_{j=1}^{b}\mathbf 1\!\left\{\sum_{a:\,|I(a)|\ge j} C(a)>0\right\},
    $$
    $$
    S=\Sigma_r(M)\ \text{for some spanning }M\text{ with }|M|\le n
    \quad\Longleftrightarrow\quad
    \sum_{a:\,I(a)=S} C(a)>0.
    $$

## Source or original work

    Shitao Li, Yang Li and Gaojun Luo, Extremal character spectra of finite projective systems. Section Five, Problem Five dot Two, on page twenty-four.

## Definitions and assumptions

    Let $q$ be any prime power and let $k,r,n$ be integers with $1\le r\le k\le n$. Write $V=\mathbb F_q^k$ and $\Pi=\operatorname{PG}(k-1,q)$. Identify the points of $\Pi$ with the one-dimensional subspaces of $V$. Write $\mathcal F_r$ for the $(k-r)$-dimensional subspaces of $V$, identified with the codimension-$r$ flats of $\Pi$. When $r=k$, the zero subspace gives the unique empty flat.
    
    A spanning projective multiset $M$ assigns a nonnegative integer multiplicity $m(P)$ to each point $P$ of $\Pi$, with the points of positive multiplicity spanning $V$. Its total multiplicity is $|M|=\sum_{P\in\Pi}m(P)$. Define
    $$
    \operatorname{Char}_M(U)=\sum_{P\subseteq U}m(P),\qquad
    \Sigma_r(M)=\{\operatorname{Char}_M(U):U\in\mathcal F_r\},\qquad
    L_r(n,k,q)=\max_{\substack{M\ \mathrm{spanning}\\ |M|\le n}}|\Sigma_r(M)|.
    $$
    Put $b=|\mathcal F_r|$ and let $\nu_r(k,q)$ be the least budget at which $L_r(n,k,q)=b$. A multiset is full-spectrum if $|\Sigma_r(M)|=|M|-r+1$, and maximum-spectrum if $|\Sigma_r(M)|=b$.

## Source attribution

Authors: Shitao Li, Yang Li, Gaojun Luo

Location: Section Five, Problem Five dot Two, on page twenty-four.

Shitao Li, Yang Li and Gaojun Luo posed both requests in Problem Five dot Two and proved the full-spectrum construction and the exact point-flat case in Theorem One dot Two. The hyperplane inclusion-exclusion formula is the formalization used for this registration.

Previous manuscript commit: `653bdb842b59ac8d7fb3ace2fcc93cfdfc9f2529`

## 中文题面

在 $2^{k-r+1}\le n-r+1$ 且 $n<\nu_r(k,q)$ 的中间区间内，确定 $L_r(n,k,q)$，尤其关注 $1<r<k-1$。更一般地，对上述定义域内的任意参数以及任意有限整数集 $S\subseteq\mathbb Z$，刻画何时存在总重数 $|M|\le n$ 的张成多重集 $M$ 使得 $\Sigma_r(M)=S$。

Lean 目标用以下显式系数公式给出极值和可实现性判据。设 $\mathcal H$ 是 $V$ 的所有超平面的集合。对 $T\subseteq\mathcal H$，以 $\mathcal F_r$ 为下标集取整系数多项式的变量 $x_U$，定义
$$
B_T(\mathbf x)=
\sum_{\substack{P\in\Pi\\ P\subseteq H\ \forall H\in T}}
\prod_{\substack{U\in\mathcal F_r\\ P\subseteq U}}x_U,
\qquad
G(\mathbf x)=\sum_{T\subseteq\mathcal H}(-1)^{|T|}\sum_{m=0}^{n}B_T(\mathbf x)^m.
$$
对每个 $a\colon\mathcal F_r\to\{0,\ldots,n\}$，记 $I(a)=\{a(U):U\in\mathcal F_r\}$ 及 $C(a)=[\prod_{U\in\mathcal F_r}x_U^{a(U)}]G(\mathbf x)$，其中方括号表示提取所指单项式的系数。

证明中间区间内的极值公式，以及适用于上述整个定义域的可实现性判据。
$$
L_r(n,k,q)=\sum_{j=1}^{b}\mathbf 1\!\left\{\sum_{a:\,|I(a)|\ge j} C(a)>0\right\},
$$
$$
\exists M\quad \bigl(M\text{ 张成}\ \land\ |M|\le n\ \land\ S=\Sigma_r(M)\bigr)
\quad\Longleftrightarrow\quad
\sum_{a:\,I(a)=S} C(a)>0.
$$
