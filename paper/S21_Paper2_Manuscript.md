# First-Collision Observability in a Finite-Field Three-Body System

Kota Akima · FICTOSYNTH, Japan · <contact@fictosynth.com>  
December 2026 · v1.0.1

**MSC 2020** 37P25, 93B07, 68Q45  
**Subjects** math.DS, cs.FL

## Abstract

We study reset experiments on three labelled particles over a prime field of order $p\ge7$. Each reply gives the first collision time and all colliding pairs, or records survival. At unit coupling we exhibit two families of states. Within each family, all states agree on every forward query, yet a single query repeating an inverse word distinguishes them all. The worst-case total word budget on either family grows linearly in $p$ even with adaptive resets. Three other families yield at least $3(p-5)$ ambiguous states at unit coupling, even with all forward and inverse words available. For each coupling we classify the states that collide on all six possible first steps. At any fixed coupling other than one, the colliding pairs at these steps distinguish all such states. A census with unknown coupling finds exactly $3(p-5)$ ambiguous states with true coupling one for $p=17,31,43,61$.

## 1. Reset experiments and exact fibres

How much can a collision reveal if it ends the experiment? Sequential machine experiments [2, 3, 4] motivate distinguishing states by input strings. Linear observability [5] motivates stacking measurement rows. Here the rows available to an observer depend on the unknown state. A failed test reveals an equation, and every earlier successful test reveals an exclusion. We use the dynamics of Paper I [1]. There the forward query tests whether a prefix admits infinite continuation. Here a finite query ends at the first collision or when its last word is complete.

Varying $p$ changes the number of candidates while keeping the inputs and collision rule fixed. We can thus compare two costs of identification as the field grows. Section 2 shows how the number of resets can stay constant while the required word budget grows linearly in $p$.

### Dynamics

Fix a prime $p\ge7$ and $k\in\mathbb{F}_p$. Let $q_i,P_i\in\mathbb{F}_p$ with $\sum_i P_i=0$. On a selected pair $ij$, add $d=k(q_j-q_i)$ to $P_i$ and subtract $d$ from $P_j$. Then add the two updated momenta to their respective positions. The third particle stays fixed throughout. To invert this map, subtract the two momenta from the positions, recompute $d$ from the restored positions and undo the kick. Both maps are linear and commute with joint translation of the positions.

Use the reduced column $z=(x,y,u,v)^\top$ with representative

$$
 q=(0,x,y),\qquad P=(u,v,-u-v),\qquad \ell(z)=(x,y-x,-y).
$$

Legality means that all three gaps are nonzero. Scaling to $x=1$ gives the unique representative $[1:y:u:v]$ with $y\ne0,1$ in each legal projective orbit. The chart has $p^2(p-2)$ points.

### Inputs and outputs

Write $A=12$, $B=23$, $C=31$. Words execute from left to right. Put $W=(ABC,ACB,BAC,BCA,CAB,CBA)$ and append their inverses in matching order to form $\Omega$. Write $W^*$ and $\Omega^*$ for all finite lists over the respective alphabets, including the empty list. Lower case specifies inverse microsteps in execution order, so $cba=(ABC)^{-1}=C^{-1}B^{-1}A^{-1}$. One reset restores the same initial state and coefficient. One query $Q\in\Omega^L$ specifies $L$ words, hence $3L$ microsteps. Test all gaps after every microstep. Return $\mathcal{E}_k(z,Q)=(0,0)$ on survival. Otherwise stop at the first hit and return its global microstep index $t$ and the complete mask $\mu$. Pair bits $12,23,31$ have weights $1,2,4$. Two zero gaps force a third, so a hit has mask $1,2,4$ or $7$.

### Proposition 1 · Exact response fibres

Let $M_s$ be the unguarded product through microstep $s$, with the first matrix on the right. For $\lambda\in\mathbb{F}_p^\times$ we have $\mathcal{E}_k(\lambda z,Q)=\mathcal{E}_k(z,Q)$. In the legal chart, the fibre at $(t,\mu)$, $1\le t\le3L$, is

$$
 \bigcap_{\substack{1\le s<t\\j}}\{\ell_j M_s z\ne0\}
 \;\cap\!\bigcap_{j\in\mu}\{\ell_j M_t z=0\}
 \;\cap\!\bigcap_{j\notin\mu}\{\ell_j M_t z\ne0\}.
$$

Here membership refers to the bits of $\mu$. Survival requires every tested gap to be nonzero. Rank three of the stacked homogeneous hit rows of a consistent transcript suffices for a unique point.

**Proof**

Each step commutes with scaling, which preserves the zero pattern. Up to the first failed test the guarded and unguarded states agree. The three intersections respectively enforce the first hit time, all reported contacts, and the absence of unreported contacts. If a prefix of $d$ words survives, the suffix starts at its endpoint. A hit at suffix time $t$ then has global time $3d+t$. A hit in the prefix ends the query immediately. Finally, rank three leaves a one-dimensional kernel, whose legal points all have the same normalization.

### A finite certificate

Take $p=61$, $k=1$. Restrict $y+u+v=1$ to the 3,248 points that survive $CBA$. For each point stack all positive rows from the $12+144=156$ queries of one or two words. The rank distribution is

| Rank | 1 | 2 | 3 |
|---|---|---|---|
| Guarded points | 1,513 | 1,486 | 249 |

For example $[1:3:1:58]$ has rank three. Each of $z_A=[1:20:24:18]$ and $z_B=[1:50:13:60]$ has 64 hits, all with rows proportional to $(1,-1,-1,-1)$. This rank collapse concerns the two samples. A triple hit in general can contribute two independent equations.

The following common list is fixed before observing any replies. Counts intersect successive exact fibres starting from all 219,539 legal points, without using the sheet as prior information.

| Reset query | $z_A$ reply | Remaining | $z_B$ reply | Remaining |
|---|---|---|---|---|
| $\mathsf{acb\ acb\ ABC}$ | $(7,2)$ | 2,872 | $(8,2)$ | 2,923 |
| $\mathsf{ACB\ cab\ cab\ ABC}$ | $(10,1)$ | 44 | $(10,2)$ | 43 |
| $\mathsf{CAB\ CAB\ BCA\ ABC}$ | $(11,2)$ | 1 | $(10,4)$ | 1 |

For $z_A$ alone, $\mathsf{bac\ BCA\ ABC}$ returns $(8,7)$ and leaves 53 points. The first row of the table then leaves one. Purely forward certificates also exist. Both begin with $\mathsf{ACB\ ABC\ CBA}$, giving $(8,4)$ and 2,810 points. For $z_A$, continue with $\mathsf{ACB\ ABC\ ABC\ CAB}$ and $\mathsf{ACB\ BAC\ CAB\ CAB}$, giving $(11,4),(12,1)$ and counts $47,1$. For $z_B$, use $\mathsf{ACB\ ACB\ ACB\ BAC}$ and the last table row, giving $(11,4),(10,4)$ and counts $45,1$.

These certificates establish sufficiency for specified targets. At most four words give at most twelve possible hit times, four masks per time and one survival outcome. Even an adaptive tree of three resets has at most $(1+12\cdot4)^3=49^3=117{,}649<219{,}539$ leaves. Such a tree cannot identify every point.

## 2. What changes when inverse words are allowed?

Throughout this section $k=1$. Write

$$
 R=\mathbb{F}_p\setminus\{0,1,-1,2,1/2\}.
$$

The five exclusions are distinct, so $|R|=p-5$. We call a point on a listed line regular when its parameter $y$ lies in $R$. A superscript circle denotes this restriction. The excluded legal parameters can fail different tests. Define

$$
\begin{aligned}
 H_1(y)&=[1:y:1-y:y], & H_2(y)&=[1:y:y-1:-y],\\
 J_+(y)&=[1:y:-1:1-y], & J_-(y)&=[1:y:-y:1],\\
 H_3(y)&=[1:y:-(y+1)/3:(2-y)/3].
\end{aligned}
$$

Stage A records all forward replies $\mathcal{E}_1(\cdot,W^*)$ and the six inverse survival bits $\mathbf{P}_1$ in the order $cba,bca,cab,acb,bac,abc$. A bit is $1$ if the inverse word completes and $0$ if a collision interrupts it. In Paper I, membership in $P_1(s)$ requires a predecessor with an infinite past. Here each bit tests just one word.

Stage B records all replies $\mathcal{E}_1(\cdot,\Omega^*)$, including those to mixed queries, and hence refines Stage A. At either stage, states with the same record, or signature, form one class.

### Theorem 2 · Forward classes and bidirectional resolution

For every prime $p\ge7$ the following hold in the entire fixed-law chart.

1. Each of $H_1^\circ,H_2^\circ,H_3^\circ$ is one Stage A class of size $p-5$.

2. The single query $(cba)^{p-1}$ is injective on $H_1^\circ$, and $(bca)^{p-1}$ is injective on $H_2^\circ$. All their points are Stage B singletons.

3. Each of $H_3^\circ,J_+^\circ,J_-^\circ$ is one Stage B class of size $p-5$. Thus at least $3(p-5)$ points are ambiguous at Stage B.

**Proof of part 1**

At the forward openings $A,B,C$ the time is always one. Substitution gives

| Line | $A$ | $B$ | $C$ | $\mathbf{P}_1$ | Forced equalities |
|---|---|---|---|---|---|
| $H_1^\circ$ | 2 | 4 | 1 | `100110` | $v=y,\ u+v=1$ |
| $H_2^\circ$ | 4 | 1 | 2 | `011001` | $u=y-1,\ v=-y$ |
| $H_3^\circ$ | 1 | 2 | 4 | `000000` | $v-u=1,\ -u-2v=y-1$ |

The first two masks in each row force the displayed equalities. On $H_3$ the other gaps exclude $2y=1$, $y=-1$ and $y=2$ in order. Each inverse opening there hits its active pair.

On $H_1$ the triples after successive letters of $cba$ are

$$
(2-y,y,-2),\quad(2-2y,2y-1,-1),\quad(-2y,y,y).
$$

For $bca$ they are $(1-y,2y,-y-1)$, $(2-2y,1,2y-3)$ and $(0,1-y,y-1)$. The last zero forces failure unless an earlier hit has already stopped the query. Cyclic relabelling preserves the line and sends $y$ to $1/(1-y)$ or its second iterate. The three cyclic versions of $cba$ survive together exactly on $R$. Their first letters alone exclude the three omitted legal values. Exchanging labels 1 and 2 and renormalizing sends $H_1(y)$ to $H_2(1-y)$ and $cba$ to $bca$. Every forward suffix is unobserved after the first hit, proving the class claims.

**Proof of part 2**

The unguarded $cba$ matrix and its nilpotent part are

$$
 R_0=\begin{pmatrix}0&-1&0&-1\\0&-1&0&0\\0&0&-1&0\\1&-1&0&-2\end{pmatrix},
 \qquad N=R_0+I_4,\qquad N^2=0.
$$

Indeed $Nz=(x-y-v)(1,0,0,1)^\top$. Hence $R_0^j=(-1)^j(I_4-jN)$. Put $h=j(2y-1)$. Up to the common sign, the start of word $j+1$ on $H_1$ is $(1+h,y,1-y,y+h)$. Applying its three microsteps gives

| Last step | $12$ | $23$ | $31$ |
|---|---|---|---|
| $c$ | $h-y+2$ | $y$ | $-h-2$ |
| $b$ | $2-2y$ | $(j+1)(2y-1)$ | $-h-1$ |
| $a$ | $-h-2y$ | $h+y$ | $y$ |

For $0\le j\le p-2$, every entry is affine in $y$ and none is the zero polynomial. For instance, $j+1\ne0$ in the middle row, and if $2j=1$ the top left entry is the nonzero constant $3/2$. The residue $j=-(2y-1)^{-1}$ exists and differs from $-1$ because $y\ne1$. Its representative therefore lies in the indicated range. At that word the third gap after $b$ vanishes unless execution has stopped earlier.

The first hit time recovers $j$ and the row. Any set bit chooses an equation with exactly one root. This argument uses only the executed prefix. The label exchange gives the second assertion, swapping the $23$ and $31$ bits. The Stage A class restriction then gives singleton classes in the whole chart.

**Proof of part 3**

The $H_3^\circ$ signature was computed above. On $J_+$ write $r_i=q_i-P_i=q_{i+1}$ with cyclic indices. An inverse opening restores the selected positions to their $r$ values. The three bystander contacts force these same values on every point with the same signature. On $J_-$ they instead force $r_i=q_{i-1}$. The masks are

Forward word masks at $t=2$ and inverse opening masks at $t=1$.

| Line | $ABC$ | $ACB$ | $BAC$ | $BCA$ | $CAB$ | $CBA$ | $a$ | $b$ | $c$ |
|---|---|---|---|---|---|---|---|---|---|
| $J_+^\circ$ | 1 | 4 | 1 | 2 | 4 | 2 | 2 | 4 | 1 |
| $J_-^\circ$ | 2 | 1 | 2 | 4 | 1 | 4 | 4 | 1 | 2 |

For example on $J_+$ the gaps after $A$ are $(1-y,2y-1,-y)$. After $AB$ and $AC$ they are $(0,1,-1)$ and $(1-2y,2y-1,0)$. Cycling gives the remaining tests. The three forward openings jointly exclude $1/2,-1,2$. Reflection gives the second row. These signatures leave no executable suffix, and the inverse $a$ masks distinguish all three families. This proves exactness of each class without classifying the rest of the chart.

### Proposition 2 · Word budget

On $H_1^\circ$ the two-word query $cba\,ACB$ hits only for $y=-1/2$. On $H_2^\circ$ the query $bca\,ABC$ hits only for $y=3/2$. Both exceptional replies are $(6,1)$. If an adaptive reset protocol identifies every parameter of either regular line with worst-case total specified word length $L$, then $9L\ge p-6$.

**Proof**

After $cba$ on $H_1^\circ$ the successive triples for the suffix $ACB$ are

$$
(2-2y,2y-1,-1),\quad (2-y,2(2y-1),-3y),\quad (2y+1,-y,-y-1).
$$

Reflection gives the second test. All nonexceptional parameters survive.

For a fixed query each unguarded prefix gap on an affine line is affine. Mark its root if it is nonconstant. A constant gap, including an identically zero gap, is shared by all parameters. Outside the marked set every prefix has a common zero pattern and hence a common first reply. Each word tests three gaps at each of three microsteps. Each nonconstant gap has at most one root, so even counting unreached tests gives at most nine marks per word.

Suppose a node has candidate set $S$ and remaining worst-case budget $L$. A leaf can identify at most one candidate. At a query of length $d$ at most $9d$ candidates are marked. If any unmarked candidates remain, their common branch has budget at most $L-d$. Induction on the decision tree gives

$$
 |S|\le 9d+9(L-d)+1=9L+1.
$$

If that branch is empty the bound already follows from the marks. This argument only charges realized branches. For a terminating protocol on a finite set one may prune unrealized branches first. Initially $|S|=p-5$, proving the claim.

Combined with Theorem 2, the optimal worst-case word budget is $\Theta(p)$, with an upper bound of $p-1$ words in a single reset query. In particular the number of resets can stay constant while the required total specified length grows. Executed microsteps may be fewer because of early stopping.

### A bounded-depth check

Each entry below is the maximum remaining class size on either line after comparing the full vector of all $12^2=144$ two-word responses. Both lines give the same row.

| $p$ | 7 | 13 | 17 | 31 | 43 | 61 |
|---|---|---|---|---|---|---|
| Regular points per line | 2 | 8 | 12 | 26 | 38 | 56 |
| Largest two-word class | 1 | 1 | 1 | 8 | 20 | 38 |
| Distinct long-query hits | 2 | 8 | 12 | 26 | 38 | 56 |

At $p=61$ even this entire collection leaves 38 parameters together. A single long query separates all 56. The calculation concerns the two indicated lines at known coupling. Complete refinement with unknown coupling has a different domain and counts classes over that full domain.

## 3. Immediate collisions at all six openings

Let $B_k$ be the set of legal chart states at which $A,B,C,a,b,c$ all hit at microstep one. Triple masks are allowed. A word that fails on its second or third step does not certify immediate collision.

### Theorem 3 · Classification of $B_k$

For every prime $p\ge7$, $B_1$ is the full legal $H_3$, of size $p-2$. Exactly $H_3^\circ$ has single-pair masks throughout. For $k\ne1$, put $f(t)=t^2-t+1$ and

$$
 T_k=\{3-2k,\ k-1,\ 1-k/2\}.
$$

Then $z\in B_k$ if and only if $f(y)=0$ and one of the following holds.

| State | Additional condition |
|---|---|
| $H_3(y)$ | $3(k-1)^2+4=0$ |
| $J_+(y)$ | $y\in T_k$ |
| $J_-(y)$ | $1-y\in T_k$ |

At fixed $k\ne1$ the vector of six opening masks is injective on $B_k$.

**Proof**

An inverse opening on $ij$ hits exactly if $r_i=r_j$ or one of these two values equals the untouched $q_l$. If $r_i=r_j=a$ and $r_l=b\ne a$, the other two tests force $\{a,b\}=\{q_i,q_j\}$. Since $\sum r_i=\sum q_i$, this implies $a=q_l$, impossible. Three equal $r$ values give their common centroid and hence $H_3$. For three distinct values each $q_l$ must occur among the other two $r$ values, giving a derangement. These are exactly $J_+$ and $J_-$. Conversely all three forms pass the inverse collision tests.

Normalize a cyclic edge to positions $(0,1,t)$. Cycling replaces $t$ by $D(t)=1/(1-t)$, with $D^3(t)=t$. On $H_3$ the moved positions are $k-(1+t)/3$ and $(5-t)/3-k$. They agree precisely at $k=1$. Otherwise the orbit must lie in $\{(3k-1)/4,(5-3k)/4\}$. A three-cycle is too large, so $D(t)=t$, or $f(t)=0$. The two thresholds sum to one and

$$
 16 f((3k-1)/4)=3\bigl(3(k-1)^2+4\bigr).
$$

Under the displayed coefficient condition the thresholds are distinct and exhaust the roots of $f$, proving the converse.

On $J_+$ the moved positions are $k-1$ and $2-t-k$. Their three possible contacts give $a_0=3-2k$, $b_0=k-1$, $c_0=1-k/2$. A distinct cycle would have order $a_0,b_0,c_0$ or $a_0,c_0,b_0$ up to rotation. In the first order $(1-a_0)b_0=(1-b_0)c_0=1$ yields

$$
 2k^2-4k+1=k^2-4k+2=0.
$$

Subtracting the first polynomial from twice the second gives $-4k+3=0$. Substitution of $k=3/4$ into the first yields $-7/8=0$, forcing characteristic seven. Then $k=6$ in $\mathbb F_7$ and $a_0=b_0$. In the other order $(1-a_0)c_0=1$ gives $f(b_0)=0$, making $b_0$ fixed. Both contradict distinctness. Thus membership in $T_k$ together with a fixed point is necessary and sufficient. Reflection gives $J_-$. The test $2(1-t)=k$ works also at $k=0$.

At $k=1$ the cyclic thresholds $1,0,1/2$ are not roots of $f$, so only the centroid line remains. Its triples occur precisely at the three excluded legal values. Away from $k=1$ every root is regular, by substitution. The inverse $a$ masks $1,2,4$ distinguish $H_3,J_+,J_-$ respectively. Within each family any bit of the forward $A$ mask fixes a single parameter by the moved-position formulas. This remains valid if more than one bit is set.

### Consequences

For $p\equiv2\pmod3$ a root of $f$ would give a nontrivial cube root $-y$ of unity, impossible since $3\nmid p-1$. Thus $B_k$ is empty for all $k\ne1$ in those fields. For $k=2$ the cyclic tests give $-1,1,0$, none a root. The centroid condition becomes $7=0$. Exactly two states occur, both at $p=7$,

$$
 [1:3:1:2],\qquad [1:5:5:6].
$$

They have forward $A$ masks $4$ and $2$. For $p=13,k=5$ the four states are

$$
 [1:4:7:8],\quad [1:4:12:10],\quad [1:10:3:1],\quad [1:10:5:6].
$$

Immediate stopping and ambiguity are distinct properties.

## 4. Joint inference of the coupling and the state

Allow $k$ to be unknown and fixed across resets. The joint universe consists of $p$ disjoint tagged charts, including $k=0$, with $p^3(p-2)$ candidates. Retaining that tag in transitions does not reveal it to the observer. A successful word renormalizes the state at the same $k$. A failed word supplies only a terminal reply. A joint class consists of all state and coupling pairs with the same replies to every finite query.

### Full refinement

Start with one colour. At each round retain the previous colour and append twelve ordered tags. A terminal tag encodes the local time and mask. A success tag carries the previous colour of the successor. Compare the entire record for equality, as in partition refinement [6]. Equality after round $d$ is equivalent to agreement on all queries of length at most $d$. Indeed the first word either terminates or adds three to a positive suffix time, leaving exactly the previous round's test on its successor. This proves the induction in both directions. A stable partition therefore compares all finite queries. Adaptive resets preserve indistinguishability by induction on the transcript.

The OMEN kernel uses bits $12,31,23$ and packs a terminal tag as $8t+m$. The specimen convention uses $12,23,31$ and $16t+m$. Decode the time, interchange the last two mask bits and repack before comparing individual observations. A refinement round tests an entire transition table. It is neither one reset nor one executed word.

### Viability

Independently iterate deletion of points with no successful forward word to the remaining set. The fixed point comprises the states admitting an infinite forward path. This flag scores ambiguity after refinement. Removing transient states in advance could erase observable continuations. At $k=0$ and $P=0$, for example, all shapes survive every query unchanged and give the same observations.

### Finite census

The four complete refinements give the following results. The last three columns count states with true $k=1$. The column $A_1$ counts members of nonsingleton joint classes, $X_1$ counts members of classes meeting another law, and $V_1$ counts forward-viable members of nonsingleton classes.

| $p$ | States | Round 2 | Stable classes | Rounds | $A_1$ | $X_1$ | $V_1$ |
|---|---|---|---|---|---|---|---|
| 17 | 73,695 | 73,185 | 73,619 | 5 | 36 | 0 | 0 |
| 31 | 863,939 | 840,318 | 863,615 | 9 | 78 | 0 | 0 |
| 43 | 3,259,787 | 3,157,326 | 3,258,805 | 14 | 114 | 0 | 0 |
| 61 | 13,391,879 | 13,011,487 | 13,389,053 | 23 | 168 | 0 | 0 |

Rounds include the final equality check. Across 17,589,300 states, the minimum ratio of round-two to stable class counts is 96.886% to three decimal places. This measures convergence of class counts. It gives no two-word individual identification rate. Theorem 2 gives the lower bound $A_1\ge3(p-5)$ for every prime $p\ge7$, since hiding the coupling preserves each fixed-law ambiguity. In the four computed rows equality holds. Whether these three classes exhaust the ambiguity at unit coupling for every prime remains open.

### Proposition 3 · A mixed-law class

For every prime $p\ge13$, at least $2p-16$ joint candidates in one class have the same replies to every finite query. They include $p-5$ points at $k=1/2$ and $p-11$ points at $k=3/2$.

**Proof**

Set $m=(1+y)/3$ and $P_i=(2k-1)(q_i-m)$. Use $y\in R$ for the first coefficient and $y\in R\setminus E$ for the second, where

$$
 E=\{4/5,1/5,5/4,5,-4,-1/4\}.
$$

After clearing denominators the pairwise differences within $E$ and against the five exclusions have no prime factors above $7$. Thus the stated counts hold for $p\ge13$. Each forward opening hits the selected pair. Indeed its new gap is $(1-2k)(q_j-q_i)+P_j-P_i=0$, and a triple would require the untouched position to equal $m$.

For $cba$ the absolute positions in order are

| After | $k=1/2$ | $k=3/2$ |
|---|---|---|
| $c$ | $(0,1,y)$ | $(2m,1,(2-y)/3)$ |
| $cb$ | $(0,1,y/2)$ | $(2m,(2y-1)/3,(8-y)/6)$ |
| $cba$ | $(y/2,1/2+y/4,y/2)$ | $((8-y)/6,(y+10)/12,(8-y)/6)$ |

Only the second law adds a second-step exception outside the original exclusions, namely $4/5$. Relabelling and renormalizing generates the orbit $E$ under $y\mapsto1-y$ and $y\mapsto1/y$. Consequently all inverse words hit at time three with masks $4,2,4,1,2,1$ in inverse order as listed in Section 2. Every first word terminates, proving the all-query claim even with adaptive resets. The count is a lower bound on class size.

### Proposition 4 · Four resets for two specified joint targets

At $p=61$, start from all 13,391,879 candidates with hidden law. Use the three fixed queries in Section 1. If the first response was $(7,2)$, ask $ABC$ fourth. If it was $(8,2)$, ask $cba$ fourth. These branches uniquely identify $(1,z_A)$ and $(1,z_B)$ respectively.

**Finite verification**

For each candidate and each reset, execute the original absolute-coordinate steps until the first collision or survival. Retain exactly those candidates with the stated target's reply. The first three replies per target are given in Section 1. The complete intersections have sizes

| Target | After 1 | After 2 | After 3 | After 4 | Last reply |
|---|---|---|---|---|---|
| $(1,z_A)$ | 160,301 | 1,656 | 17 | 1 | $(2,2)$ |
| $(1,z_B)$ | 152,776 | 1,612 | 13 | 1 | $(1,2)$ |

The reproduction script `reproduce_paper2.py` checks the surviving tuples explicitly. The fourth query depends only on the observed first reply. The assertion makes no guarantee on any other target and gives no minimality result.

## Verification and scope

The Lean 4 formalization uses Mathlib [7, 8]. Both are pinned to v4.36.0. The following entry points are in namespace `Echo`. The implementation uses triples of Boolean values for the full mask. The inverse matrix is represented by its action on columns. Each reported bit defines a linear row on its unguarded prefix. The rank certificate uses the first-hit fibre to place the state in the kernel of those rows.

| Statement | Lean declarations |
|---|---|
| Concatenation and fibres | `concat`, `stopped`, `survival`, `exact_fiber`, `mask_exact` |
| Scaling and rank | `projective`, `advance_affine`, `rank_certificate` |
| Theorem 2(1) | `class_H1`, `class_H2`, `classA_H3`, `line_size` |
| Theorem 2(2) | `inverse_matrix`, `square_zero`, `power`, `long_H1`, `long_H2` |
| Theorem 2(3) | `class_H3`, `class_Jp`, `class_Jm`, `terminal_count` |
| Proposition 2 | `short_H1`, `short_H2`, `linear_budget`, `attainable` |
| Theorem 3 | `classify_one`, `classify`, `mask_injective`, `two_iff` |
| Fixed-law certificates | `witness0` through `witness4`, `unique0` through `unique4` |

All 164 public theorems were checked for transitive axiom dependencies. The union was `propext`, `Classical.choice` and `Quot.sound`. The independent Python program checks the six listed fields, including all coefficients for Theorem 3, the rank census and the finite query intersections. The joint census and Propositions 3 and 4 in Section 4 are outside this Lean inventory.

For E1 the Python check authenticates the canonical JSON and verifies its totals. A separate replay of the original WebAssembly kernel checks the rounds, per-law results and examples. The E1 SHA-256 covers the ordered result array serialized as compact JSON after removing elapsed seconds and allocated memory. Its hexadecimal digits, read consecutively, are

`364045e359158c63a323919f192ae35c9301d7676284a077806f78da68f0978e`

The repository for code and proofs is <https://github.com/luxeterna-lub/s21-paper2>. An interactive specimen at <https://fictosynth.com/echo/> illustrates the observation convention.

## Discussion

An observer who sees only survival can miss distinctions carried by the first failed microstep. The converse limitation is just as concrete. Even a full pair mask at every failure cannot extend an experiment past a terminal first word. At unit coupling these two mechanisms coexist in the same chart. The long inverse query uses a moving affine zero to separate points. On the three terminal families the available tests end before such a sequence of zeros can be sampled.

The census leaves open whether the three terminal families exhaust unit-coupling ambiguity at every prime. The lower and upper bounds for the word budget also leave a constant-factor gap. A sharper estimate would have to account for repeated roots among the nine tests in a word and for roots hidden by earlier stops.

## AI assistance and author contributions

Kota Akima directed the research. LUX (OpenAI ChatGPT) assisted with the mathematical audit and the revised proof strategy. HIBIKI (Google Gemini) assisted with the earlier S21 exploration underlying this work. OpenAI Codex assisted with Lean proofs, independent computation, literature checks and manuscript preparation. Responsibility for checking the arguments, numerical results and final text rests with Kota Akima.

## References

[1] K. Akima. *Mirror Cycles and Temporal Observability in a Noncommutative Three-Body System over Finite Fields*. Zenodo, 2026. [DOI 10.5281/zenodo.25074552](https://doi.org/10.5281/zenodo.25074552). Code and proofs at <https://github.com/luxeterna-lub/s21-paper1>.

[2] E. F. Moore. Gedanken-experiments on sequential machines. In C. E. Shannon and J. McCarthy (eds.), *Automata Studies*, Annals of Mathematics Studies 34, Princeton University Press, 1956, pp. 129–154. DOI 10.1515/9781400882618-006.

[3] A. Gill. *Introduction to the Theory of Finite-State Machines*. McGraw-Hill, 1962.

[4] D. Lee and M. Yannakakis. Principles and methods of testing finite state machines—a survey. *Proceedings of the IEEE* 84(8), 1090–1123, 1996. DOI 10.1109/5.533956.

[5] R. E. Kálmán. Mathematical description of linear dynamical systems. *Journal of the Society for Industrial and Applied Mathematics, Series A, Control* 1(2), 152–192, 1963. DOI 10.1137/0301010.

[6] R. Paige and R. E. Tarjan. Three partition refinement algorithms. *SIAM Journal on Computing* 16(6), 973–989, 1987. DOI 10.1137/0216062.

[7] L. de Moura and S. Ullrich. The Lean 4 theorem prover and programming language. In *Automated Deduction—CADE 28*, LNCS 12699, Springer, 2021, pp. 625–635. DOI 10.1007/978-3-030-79876-5_37.

[8] The mathlib Community. The Lean mathematical library. In *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs*, ACM, 2020, pp. 367–381. DOI 10.1145/3372885.3373824.
