# Wythoff-type games on power-of-two blocks with deleted diagonal labels and extra jumps: complete proof

The statement proved here is the one in `target.md`, in full. Section 9
says where each part is proved. No step of the proof relies on a
computation.

## 0. Conventions

N = {0,1,2,...}; ⊕ is bitwise exclusive or; mex S is the least nonnegative
integer not in S. Throughout h = 2^k, the sets L_e ⊆ {0,...,h−1} are
arbitrary except that Q_+(x) → ∞ and Q_−(x) → ∞, and J is a set of ordered
pairs of positive integers. |·| applied to a set is its size. We use

    α_s = (1 − 1/λ_{−s})/(1 − 1/Λ),  μ_s = α_s/(λ_s − 1),  Λ = λ_+λ_−,
    β_s = α_s/λ_s,  λ_min = min(λ_+,λ_−),  λ_max = max(λ_+,λ_−),
    μ_min = min(μ_+,μ_−).

**Identities.** For both signs s

    α_s + β_{−s} = 1,   1/β_s = 1/α_s + 1/μ_s,   β_s/μ_s = 1 − 1/λ_s,
    0 < α_s < 1.                                                    (0.1)

Indeed α_s + α_{−s}/λ_{−s} = [(1 − 1/λ_{−s}) + (1 − 1/λ_s)/λ_{−s}]/(1 − 1/Λ)
= (1 − 1/Λ)/(1 − 1/Λ) = 1; next 1/β_s = λ_s/α_s = 1/α_s + (λ_s − 1)/α_s; next
β_s/μ_s = (λ_s − 1)/λ_s; finally 1/λ_{−s} > 1/Λ gives α_s < 1.

Every move lowers x+y, so Grundy values are defined by recursion on x+y.
Write G(x,y) for the Grundy value of a present position.

A *triple* is (i,j,c) with i,j ∈ N and c ∈ L_{j−i}. Its *label* is
(j−i, c). Let 𝒯 be the set of all triples.

**Transposition.** Exchanging the two coordinates turns the game given by
(L_e), J into the game given by L'_e = L_{−e} and J' = {(v,u) : (u,v) ∈ J},
because r⊕t = t⊕r. It exchanges the two sides and exchanges Q_+ with Q_−,
and it keeps |J| and the function M. So a statement proved for the + side
of all games of the kind considered holds for the − side as well.

## 1. Reduction to blocks

**Lemma 1.** Let 0 ≤ r,t < h and c = r⊕t. The set
W = {r'⊕t : 0 ≤ r' < r} ∪ {r⊕t' : 0 ≤ t' < t} contains every c' with
0 ≤ c' < c and does not contain c. All its elements are < h.

*Proof.* r'⊕t = r⊕t forces r' = r, and similarly for t'; so c ∉ W. As h is a
power of two, the XOR of two numbers below h is below h. Let c' < c and let
2^p be the highest binary place where c and c' differ. There c has digit 1
and c' has digit 0. So exactly one of r, t has digit 1 at that place; say r
(the other case is symmetric). Put r' = r⊕c⊕c'. Then r' agrees with r above
place p and has digit 0 at place p, so r' < r, and r'⊕t = c'. ∎

**Proposition 2 (block recurrence).** Define v : 𝒯 → N by recursion on
i+j, and inside a block on c, by

    v(i,j,c) = mex( R(i,j) ∪ D(i,j,c) ∪ E(i,j,c) ∪ I(i,j,c) ),
    R(i,j)   = {v(i,j',c') : j' < j, c' ∈ L_{j'−i}}
               ∪ {v(i',j,c') : i' < i, c' ∈ L_{j−i'}},
    D(i,j,c) = {v(i−u,j−u,c) : 1 ≤ u ≤ min(i,j)},
    E(i,j,c) = {v(i−u,j−v',c) : (u,v') ∈ J, u ≤ i, v' ≤ j,
                                (i−u,j−v',c) ∈ 𝒯},
    I(i,j,c) = {v(i,j,c') : c' ∈ L_{j−i}, c' < c}.

Then (a) c ↦ v(i,j,c) is injective on L_{j−i}; (b) G(hi+r,hj+t) =
v(i,j,r⊕t) for every present position.

*Proof.* (a) For c' < c, v(i,j,c') ∈ I(i,j,c), so v(i,j,c') ≠ v(i,j,c).

(b) Induction on x+y, (x,y) = (hi+r,hj+t), c = r⊕t. The followers are:
- (x, hj'+t') with j' < j and 0 ≤ t' < h. As t' runs over 0,...,h−1, the
  label r⊕t' runs over 0,...,h−1 once each (h is a power of two), and the
  position is present iff r⊕t' ∈ L_{j'−i}. By induction the values are
  exactly the v(i,j',c') with c' ∈ L_{j'−i}. In the same way the followers
  (hi'+r', y), i' < i, give exactly the v(i',j,c'), c' ∈ L_{j−i'}. Together
  these are R(i,j).
- (x, hj+t') with t' < t and (hi+r', y) with r' < r. Their labels form W, and
  the present ones are those with label in W ∩ L_{j−i}. By Lemma 1 and
  induction their values are I(i,j,c) together with
  X = {v(i,j,c'') : c'' ∈ W ∩ L_{j−i}, c'' > c}.
- (x−hu, y−hu): remainders and quotient difference do not change, so the
  destination is present, and its label is c. These give D(i,j,c).
- (x−hu, y−hv') with (u,v') ∈ J: the remainders do not change; the
  destination is present iff (i−u,j−v',c) ∈ 𝒯. These give E(i,j,c).

So G(x,y) = mex(S ∪ X) with S = R ∪ D ∪ E ∪ I. The number mex S = v(i,j,c)
is not in S, and by (a) it is not in X; all smaller numbers are in S. Hence
mex(S ∪ X) = mex S. ∎

**Consequences.** Fix g. A block (i,j) is a level-g block iff v(i,j,c) = g
for some c ∈ L_{j−i}, and then c is unique by (a). We call (i,j,c) a
*level-g triple*. "Level g occupies the label (e,c)" means that some
level-g triple has label (e,c). Conversely a level-g triple (i,j,c) gives
positions of value g in all h actual rows hi+r of the block (take
t = r⊕c) and in all h actual columns. From now on we work with triples;
"row i" and "column j" mean block row and block column.

**Lemma 3 (truncation).** For an integer T ≥ 0 let
J_T = {(u,v') ∈ J : max(u,v') ≤ T}. The functions v of the games with J and
with J_T agree on all triples with max(i,j) ≤ T.

*Proof.* Follow the recursion. For max(i,j) ≤ T the sets R, D, E, I involve
only triples of the same square, and a pair (u,v') ∈ J with u ≤ i, v' ≤ j
lies in J_T. ∎

## 2. Level sets

Fix g ≥ 0.

**Lemma 4.** Each row contains at most one level-g triple, each column at
most one, and each label carries at most one level-g triple. Consequently
each row, each column and each label carries at most g triples of value
less than g.

*Proof.* Two level-g triples in the same block are excluded by Proposition
2(a). If (i,j',c') and (i,j,c) are level-g triples with j' < j then
g ∈ R(i,j), so v(i,j,c) ≠ g, a contradiction. Columns are the same. If
(i−u,j−u,c) and (i,j,c), u ≥ 1, are level-g triples, then g ∈ D(i,j,c), a
contradiction. The last sentence is the first one for g' = 0,...,g−1. ∎

**Lemma 5 (reasons).** Let τ = (i,j,c) ∈ 𝒯 not be a level-g triple. Then at
least one of the following holds:
- (V) v(τ) < g;
- (Row) row i has a level-g triple at a column j' < j;
- (Col) column j has a level-g triple in a row i' < i;
- (Diag) (i−u,j−u,c) is a level-g triple for some u ≥ 1;
- (In) (i,j,c') is a level-g triple for some c' < c;
- (Jump) (i−u,j−v',c) is a level-g triple for some (u,v') ∈ J.

*Proof.* If v(τ) > g, then g belongs to R ∪ D ∪ E ∪ I. ∎

**Lemma 6 (complete rows and columns).** (a) If row i has no level-g
triple, then Q_+(T−i) ≤ g + (h+1)i + M(T) for every integer T > i.
(b) If J is finite, every row and every column has exactly one level-g
triple. (c) The same holds if M(T) = o(T) and liminf_{T→∞} Q_s(T)/T > 0 for
both signs s.

*Proof.* (a) There are Q_+(T−i) triples (i,j,c) with i ≤ j < T. None is a
level-g triple, so Lemma 5 applies to each. (V) happens for at most g of
them (Lemma 4). (Row) and (In) do not happen. (Col): at most i columns have
a level-g triple in a row < i, and each such column accounts for at most h
of our triples; at most hi. (Diag): the level-g triple lies in one of the
rows 0,...,i−1, each of which has at most one, and it determines (j,c); at
most i. (Jump): for given (u,v') the level-g triple is the only one of row
i−u, so (u,v') determines (j,c); here u ≤ i < T and v' ≤ j < T, so at most
M(T).
(b), (c): under either hypothesis the inequality in (a) fails for large T.
Hence every row has a level-g triple, and only one by Lemma 4. Columns
follow by transposition. ∎

**Points.** The level-g triples (i,j,c) with i ≤ j are the *+ points*; the
*− points* are the + points of the transposed game, that is, the level-g
triples with j ≤ i, for which the smaller block coordinate is the column.
Triples on diagonal 0 are points of both sides. On a side s we list the
points by increasing smaller coordinate as

    p_n = (a_n, b_n, c_n),  n = 0,1,2,...,   a_0 < a_1 < ...,
    d_n = b_n − a_n ≥ 0,   ℓ_n = (d_n, c_n),

with a_n the smaller and b_n the larger block coordinate. (The a_n are
distinct by Lemma 4, and so are the b_n and the ℓ_n.) So n is the number of
points of side s with smaller coordinate less than a_n; we call n the
*index*. On side s we speak of the *side label* (e,c), e ≥ 0, c ∈ L_{se}.
There are Q_s(x) side labels with e < x.

For the + side, a side label (e,c) is *vacant before R* if no + point p_m
with a_m < R has ℓ_m = (e,c).

## 3. The rank theorem

In this section J is finite, B = g + |J|, and we treat the + side, writing
Q = Q_+. By transposition all results hold on both sides. By Lemma 6(b)
every row i has exactly one level-g triple; let π(i) be its column. By
Lemma 4 and Lemma 6(b), π is a permutation of N.

**Lemma 7 (straddling points).** Let (e,c), e ≥ 0, be a label vacant before
R. Then #{m : a_m < R, b_m ≥ R + e} ≤ B.

*Proof.* For 0 ≤ R' ≤ R put N(R') = #{m : a_m < R', b_m ≥ R'+e}; N(0) = 0.
In passing from R' to R'+1 we lose the + point with a_m < R' and
b_m = R'+e if it exists (put x = 1 if so, else x = 0), and we gain the + point
of row R' if it exists and has b ≥ R'+1+e (put y = 1 if so, else y = 0). So
N(R'+1) = N(R') − x + y, and N(R) is at most the number of R' < R with y = 1
and x = 0. For such an R' let τ = (R',R'+e,c) ∈ 𝒯. The level-g triple of row
R' is at a column > R'+e, so τ is not a level-g triple and (Row), (In) fail.
(Col) fails: a level-g triple in column R'+e and a row i' < R' would be a
+ point with a_m < R', b_m = R'+e, but x = 0. (Diag) fails: the level-g
triple would be a + point with label (e,c) and a_m < R' < R. So (V) or
(Jump) holds. All the triples τ carry the same label (e,c), so (V) happens
for at most g values R' (Lemma 4). In (Jump) with (u,v') ∈ J the level-g
triple (R'−u,R'+e−v',c) carries the label (e+u−v',c), which depends only on
(u,v'); that label carries at most one level-g triple, so (u,v') determines
R'. (It does not matter on which side that triple lies.) Hence (Jump)
happens for at most |J| values R'. ∎

**Lemma 8 (few vacant labels are passed).** For every n, at most (h+1)B
labels (e,c) with 0 ≤ e < d_n are vacant before a_n. Hence
Q(d_n) ≤ n + (h+1)B.

*Proof.* Put i = a_n, and let V be the set of those labels; assume V ≠ ∅.
For (e,c) ∈ V the triple (i,i+e,c) is not a level-g triple, since the
level-g triple of row i is at column i+d_n > i+e. For the same reason (Row)
and (In) fail. (Diag) fails by vacancy. (V) holds for at most g triples of
row i. (Jump): for (u,v') ∈ J the level-g triple is the only one of row
i−u, so it determines (e,c); at most |J| labels. (Col): column i+e has a
level-g triple in a row i' < i; it is a + point p_m with a_m < i and
b_m = i+e. Let e_1 be the least first component occurring in V, say
(e_1,c_1) ∈ V. All these p_m satisfy b_m ≥ i+e_1, so by Lemma 7 with R = i and
the label (e_1,c_1) there are at most B of them; each accounts for one e and
hence at most h labels. So |V| ≤ B + hB. The remaining labels with
0 ≤ e < d_n are labels of points p_m with a_m < a_n, i.e. m < n; there are at
most n. ∎

**Lemma 9 (packing).** For k ≥ 1, any k consecutive columns contain at most
2hk/(2h+1) + (h+1)B + h of the numbers b_m. Any k consecutive rows contain
at least k/(2h+1) − (h+1)B − h of the numbers a_m. In particular there are
infinitely many + points.

*Proof.* Let I be the set of the k columns, E = {m : b_m ∈ I}, and assume
E ≠ ∅. Choose m* ∈ E with d_{m*} maximal.

Let q be the number of m ∈ E with a_m < a_{m*}. If q ≥ 1, put for these m
u_m = a_{m*} − a_m ≥ 1 and w_m = d_{m*} − d_m ≥ 0. The u_m are distinct, so
Σu_m ≥ q(q+1)/2. Each value of w_m is taken at most h times, because each
diagonal has at most h labels and labels are not repeated. Writing
q = hx+y with 0 ≤ y < h, the least possible sum is
hx(x−1)/2 + xy = q²/(2h) − q/2 + y(h−y)/(2h), so Σw_m ≥ q²/(2h) − q/2. The
numbers b_{m*} − b_m = u_m + w_m are distinct integers in [1,k−1], so
Σ(u_m+w_m) ≤ q(k−1) − q(q−1)/2. Combining and dividing by q,
(q+1)/2 + q/(2h) − 1/2 ≤ k − 1 − (q−1)/2, that is
q(2h+1)/(2h) ≤ k − 1/2. So q < 2hk/(2h+1), also when q = 0.

The m ∈ E with a_m > a_{m*} have d_m ≤ d_{m*}. At most h−1 of them have
d_m = d_{m*}. The others have a label with first component < d_{m*} that is
vacant before a_{m*} (labels are not repeated); by Lemma 8 there are at most
(h+1)B. So |E| ≤ q + 1 + (h−1) + (h+1)B, which is the first claim.

For the second claim: each of the k rows i either has π(i) ≥ i, and then i is
one of the numbers a_m, or has π(i) < i, and then i is the larger coordinate
of a − point. By the first claim for the transposed game there are at most
2hk/(2h+1) + (h+1)B + h rows of the second kind. Let k → ∞ for the last
claim. ∎

**Lemma 10 (a passed label fills soon).** Put K = (2h+1)((2h+3)B + h). Let
p_m be a + point with d_m = e+δ, e ≥ 0, δ ≥ 1, and suppose that a label (e,c)
is vacant before a_m+δ+1. Then δ ≤ K.

*Proof.* Consider the + points p_{m'} with a_m < a_{m'} ≤ a_m+δ. Those with
d_{m'} < d_m have labels below d_m that are vacant before a_m; by Lemma 8
(for n = m) there are at most (h+1)B. Those with d_{m'} ≥ d_m have
b_{m'} ≥ a_m + 1 + e + δ = (a_m+δ+1) + e and a_{m'} < a_m+δ+1; by Lemma 7 with
R = a_m+δ+1 and the label (e,c) there are at most B. So these δ consecutive
rows contain at most (h+2)B of the numbers a_{m'}. By Lemma 9 they contain
at least δ/(2h+1) − (h+1)B − h. Hence δ ≤ (2h+1)((2h+3)B+h). ∎

**Theorem 11 (rank and occupancy).** Let J be finite, g ≥ 0, B = g+|J|,
K = (2h+1)((2h+3)B+h), R_0 = B + hK + h − 1.
(1) On either side every side label (e,c) is the label of exactly one
point. Hence every allowed diagonal label is occupied by level g exactly
once, and on side s, for all real x ≥ 0, #{n : d_n < x} = Q_s(x).
(2) On either side s and for all n, −(h+1)B ≤ n − Q_s(d_n) ≤ R_0. In
particular |n − Q_s(d_n)| ≤ R_0, and

    R_0 ≤ c_h(1+B),   c_h = 1 + h(2h+1)(2h+3).

*Proof.* We work on the + side.
(2) The lower bound is Lemma 8, and (h+1)B ≤ R_0. For the upper bound note
that ℓ_n is vacant before a_n and split the n indices m < n:
- d_m < d_n: distinct labels below d_n; at most Q(d_n).
- d_m = d_n: at most h−1.
- d_m > d_n and b_m ≥ a_n+d_n: at most B by Lemma 7 (R = a_n, label ℓ_n).
- d_m > d_n and b_m < a_n+d_n: put δ = d_m−d_n ≥ 1. Then a_m+δ < a_n, so
  a_m+δ+1 ≤ a_n and ℓ_n is vacant before a_m+δ+1. Lemma 10 gives δ ≤ K. These
  points have distinct labels on the K diagonals d_n+1,...,d_n+K; at most hK.

Adding, n ≤ Q(d_n) + R_0. Finally
R_0 = (1 + h(2h+1)(2h+3))B + h²(2h+1) + h − 1 ≤ c_h B + c_h.
(1) "At most one" is Lemma 4. Suppose the label (e,c), e ≥ 0, c ∈ L_e, is
never used by a + point. Then it is vacant before every R. Fix R and split
the + points with a_m < R in the same way, with (e,c) for ℓ_n and R for a_n:
those with d_m < e number at most Q(e); with d_m = e at most h−1; with
d_m > e and b_m ≥ R+e at most B; and those with d_m = e+δ > e and b_m < R+e
satisfy a_m+δ+1 ≤ R, so δ ≤ K, at most hK. So for every R there are at most
Q(e)+R_0 points with a_m < R, against Lemma 9. Labels (e,c) with e < 0 are
side labels of the − side. The label (0,c) belongs to both sides, and its
unique triple is the same. ∎

## 4. The forward estimate (parts 1 and 3(a))

For a side s and real t ≥ 0 let A_s(t) = #{n : a_n < t} and
P_s(t) = #{n : b_n < t}, taken over the points of side s.

**Lemma 12 (complementarity).** Suppose every row and every column has a
level-g triple (J finite or not). Then for real t ≥ 0 and both signs
⌈t⌉ ≤ A_s(t) + P_{−s}(t) ≤ ⌈t⌉ + h.

*Proof.* A_s and P_s take the same values at t and at ⌈t⌉; let t be an
integer. Take s = +. A row i < t is the smaller coordinate of a + point if its
level-g column is ≥ i, and the larger coordinate of a − point if its level-g
column is ≤ i. So each row i < t is counted once, or twice if its level-g
triple lies on diagonal 0. By Lemma 4 there are at most |L_0| ≤ h level-g
triples on diagonal 0. For s = − use columns. ∎

**Theorem 13 (forward estimate, finite J).** Let J be finite. For every
level-g block on side s, with smaller coordinate a and larger b,

    |b − λ_s a| ≤ C(1 + g + |J| + Δ(b)),
    C = (c_h + h + 1)(2λ_min − 1)/((λ_min − 1)μ_min).

*Proof.* Fix an integer T ≥ 0 and put

    H = max{|A_s(t) − α_s t| : s = ±, t integer, 0 ≤ t ≤ T},
    E = R_0 + Δ(T).

*Step 1: |P_s(t) − β_s t| ≤ H/λ_s + E + 1 for integers 0 ≤ t ≤ T.* We drop s.
There are infinitely many points, so p_n exists for every n ≥ 0, and
n = A(a_n).

Upper bound. Let b_n < t. Then a_n < t and d_n < t, so |n − αa_n| ≤ H and,
by Theorem 11 and the definition of Δ,
|n − μd_n| ≤ |n − Q(d_n)| + |Q(d_n) − μd_n| ≤ E. Hence by (0.1)

    t > b_n = a_n + d_n ≥ (n−H)/α + (n−E)/μ = n/β − H/α − E/μ,
    n < βt + H/λ + E(1 − 1/λ) ≤ βt + H/λ + E.

So P(t) ≤ βt + H/λ + E + 1.

Lower bound. Let n ≥ 0 be an integer with n < βt − H/λ − E (then t ≥ 1). We
show b_n < t. First a_n < t. Since β = α/λ,
(αt − H) − (βt − H/λ) = (1 − 1/λ)(αt − H). From 0 ≤ n < βt − H/λ
= (αt − H)/λ we get αt − H > 0, so n < βt − H/λ < αt − H ≤ A(t), which means
a_n < t. So |n − αa_n| ≤ H. Next d_n < t: otherwise
n ≥ Q(d_n) − R_0 ≥ Q(t) − R_0 ≥ μt − Δ(T) − R_0 = μt − E > βt − E, a
contradiction (β < μ by (0.1)). So |n − μd_n| ≤ E and

    b_n ≤ (n+H)/α + (n+E)/μ = n/β + H/α + E/μ
        < t − H/α − E/β + H/α + E/μ ≤ t.

So P(t) ≥ βt − H/λ − E.

*Step 2: contraction.* By Lemma 12 and α_s + β_{−s} = 1,
A_s(t) − α_s t = β_{−s}t − P_{−s}(t) + θ with 0 ≤ θ ≤ h. By Step 1,
H ≤ H/λ_min + E + h + 1. As H is finite,
H ≤ (E + h + 1)λ_min/(λ_min − 1).

*Step 3.* Let (a,b) = (a_n,b_n) be a point of side s and take T = b. Then
|n − α_s a| ≤ H and |n − μ_s d_n| ≤ E. As α_s = μ_s(λ_s − 1),

    |b − λ_s a| = |d_n − (λ_s−1)a| ≤ (E+H)/μ_s
                ≤ (E+h+1)(2λ_min−1)/((λ_min−1)μ_min),

and E + h + 1 ≤ c_h(1+B) + Δ(b) + h + 1 ≤ (c_h+h+1)(1+B+Δ(b)). ∎

**Corollary 14 (part 1).** For arbitrary J, every g ≥ 0 and every level-g
block on side s, |b − λ_s a| ≤ C(1 + g + M(b) + Δ(b)) with the constant C of
Theorem 13, which depends only on h, λ_+, λ_−.

*Proof.* By Lemma 3 with T = b the block is a level-g block of the game with
J_b on the same board. J_b is finite with |J_b| = M(b). Apply Theorem 13 to
that game. ∎

**Part 2** is Theorem 11(1). **Part 3(a):** Q_s(D) = μ_s D + O(1) for both
signs means that Δ is bounded, and Theorem 13 applies.

**Actual coordinates.** If a position (x,y) = (hi+r,hj+t) has value g and
x ≤ y, then i ≤ j and y − λ_+x = h(j − λ_+i) + (t − λ_+r), so

    | |y − λ_+x| − h|j − λ_+i| | ≤ (h−1)λ_+,                       (4.1)

and similarly with the coordinates exchanged on the − side.

## 5. The exact criterion for bounded strips (part 3(c))

For real t ≥ 0 put

    C_s(t) = Q_s((λ_s−1)t) + Q_{−s}((1−1/λ_{−s})t) − t,
    Γ = sup{|C_s(t)| : s = ±, t ≥ 0} ∈ [0,∞].

**Theorem 15 (necessity).** Let J be finite, g ≥ 0, and suppose
|b − λ_s a| ≤ K_0 for all level-g blocks on both sides. Then
Γ ≤ 4K_0/(λ_min−1) + h + 3.

*Proof.* Fix s and t ≥ 0. By Theorem 11(1), Q_s(x) = #{n : d_n < x} over the
points of side s. An index n is counted by exactly one of Q_s((λ_s−1)t) and
A_s(t) iff exactly one of d_n < (λ_s−1)t, (λ_s−1)a_n < (λ_s−1)t holds. As
|d_n − (λ_s−1)a_n| = |b_n − λ_s a_n| ≤ K_0, this forces
(λ_s−1)t − K_0 ≤ (λ_s−1)a_n < (λ_s−1)t + K_0. (If d_n is the smaller number,
then (λ_s−1)t ≤ (λ_s−1)a_n ≤ d_n + K_0 < (λ_s−1)t + K_0; if (λ_s−1)a_n is the
smaller one, then (λ_s−1)t − K_0 ≤ d_n − K_0 ≤ (λ_s−1)a_n < (λ_s−1)t.) So the
distinct integers a_n lie in a half-open interval of length 2K_0/(λ_s−1), and
there are at most 2K_0/(λ_s−1) + 1 such n.

On side −s write λ = λ_{−s}. Then (1−1/λ)b_n − d_n = a_n − b_n/λ
= −(b_n − λa_n)/λ. An index is counted by exactly one of
Q_{−s}((1−1/λ)t) and P_{−s}(t) iff exactly one of d_n < (1−1/λ)t,
(1−1/λ)b_n < (1−1/λ)t holds, and this forces b_n into the half-open interval
of length 2K_0/(λ−1) that begins at t − K_0/(λ−1). At most
2K_0/(λ_{−s}−1) + 1 such n.

By Lemma 12, |A_s(t) + P_{−s}(t) − t| ≤ h+1. Adding the three estimates,
|C_s(t)| ≤ 2K_0/(λ_s−1) + 2K_0/(λ_{−s}−1) + h + 3. ∎

**Lemma 16 (Q is nearly linear when Γ is finite).** Suppose Γ < ∞ and put
G = max(Γ,1). Let ε = min(α_+,α_−)/12,
κ = max(0, sup_{z≥1}(log_Λ z − εz)) < ∞ and c_2 = hλ_max + h + 4 + 4κ. Then
for both signs and all real 0 ≤ x' ≤ x

    (2μ_s/3)(x−x') − c_2G ≤ Q_s(x) − Q_s(x') ≤ (4μ_s/3)(x−x') + c_2G.  (QL)

*Proof.* Put Ψ_s(t) = Q_s((λ_s−1)t) − α_s t. Since
(λ_{−s}−1)(t/λ_{−s}) = (1−1/λ_{−s})t and α_s + α_{−s}/λ_{−s} = 1,
C_s(t) = Ψ_s(t) + Ψ_{−s}(t/λ_{−s}). Using this at t for s and at t/λ_{−s} for
−s and subtracting,

    |Ψ_s(t) − Ψ_s(t/Λ)| = |C_s(t) − C_{−s}(t/λ_{−s})| ≤ 2Γ.          (5.1)

Between x' ≤ x there are at most x−x'+1 integers e with x' ≤ e < x, so
0 ≤ Q_s(x) − Q_s(x') ≤ h(x−x'+1). As 0 < α_s < 1 ≤ hλ_max, for all t,t' ≥ 0

    |Ψ_s(t) − Ψ_s(t')| ≤ hλ_max|t−t'| + h.                           (5.2)

Put l = |t−t'| and let k ≥ 0 be the least integer with l/Λ^k ≤ G. Then k = 0
if l ≤ G, and k ≤ 1 + log_Λ(l/G) if l > G. Apply (5.1) k times to t and k
times to t', and then (5.2) at t/Λ^k and t'/Λ^k:

    |Ψ_s(t) − Ψ_s(t')| ≤ hλ_max G + h + 4Γk.

If l > G then Γk ≤ G + G log_Λ(l/G) ≤ G + εl + κG. In all cases, as G ≥ 1,
|Ψ_s(t) − Ψ_s(t')| ≤ 4εl + c_2G. Put t = x/(λ_s−1), t' = x'/(λ_s−1). Then
Q_s(x) − Q_s(x') − μ_s(x−x') = Ψ_s(t) − Ψ_s(t'), and
4εl ≤ (α_s/3)(x−x')/(λ_s−1) = (μ_s/3)(x−x'). ∎

**Theorem 17 (sufficiency).** Let J be finite, g ≥ 0, and Γ < ∞. Then for
every level-g block on side s

    |b − λ_s a| ≤ C'(1 + g + |J| + Γ),
    C' = (3/(2μ_min))·[ρ(c_h + c_2 + h + 3) + c_h + c_2],
    ρ = (λ_min+1)/(λ_min−1),

with c_h from Theorem 11 and c_2 from Lemma 16. C' depends only on h, λ_+,
λ_−.

*Proof.* Put G = max(Γ,1). Fix a real T ≥ 0. For 0 ≤ t ≤ T let

    V_s(t) = A_s(t) − Q_s((λ_s−1)t),   X_s(t) = P_s(t) − Q_s((1−1/λ_s)t),
    H = sup{|V_s(t)| : s = ±, 0 ≤ t ≤ T}.

H is finite, since A_s(t) ≤ T+1 and Q_s((λ_s−1)t) ≤ h(λ_sT+1). By Lemma 12
and the definition of Γ,

    |V_s(t) + X_{−s}(t)| = |A_s(t) + P_{−s}(t) − t − C_s(t)| ≤ Γ + h + 1. (5.3)

*Step 1: |X_s(t)| ≤ θ_sH + R_0 + c_2G + 1 with θ_s = 2/(λ_s+1).* Fix s and
0 ≤ t ≤ T, and drop s. Put

    m_0 = θH + R_0 + c_2G,   y = (1−1/λ)t,   q = Q(y).

Note that t/λ + y = t and y/(λ−1) = t/λ and (λ−1)t = λy. For a point p_n put
z = (λ−1)a_n − y and z' = d_n − y. Then

    b_n − t = a_n + d_n − t/λ − y = z/(λ−1) + z'.                     (5.4)

We also need the elementary fact

    (2/(λ−1))·max(H − m_0 + c_2G, 0) ≤ θH,                            (5.5)

which holds because H − m_0 + c_2G = (1−θ)H − R_0 ≤ ((λ−1)/(λ+1))H.

(i) *If b_n < t then n < q + m_0.* Suppose b_n < t and n ≥ q + m_0. As
a_n ≤ b_n < t ≤ T and n = A(a_n), we have Q((λ−1)a_n) ≥ n − H
≥ Q(y) + m_0 − H. If z < 0, then (QL) gives
(2μ/3)|z| − c_2G ≤ Q(y) − Q((λ−1)a_n) ≤ H − m_0. So in all cases
z ≥ −(3/(2μ))max(H − m_0 + c_2G, 0). By Theorem 11,
Q(d_n) ≥ n − R_0 ≥ Q(y) + θH + c_2G > Q(y), so z' > 0, and (QL) gives
θH + c_2G ≤ (4μ/3)z' + c_2G, i.e. z' ≥ (3/(4μ))θH. By (5.4) and (5.5),
b_n − t ≥ (3/(4μ))[θH − (2/(λ−1))max(H − m_0 + c_2G, 0)] ≥ 0, a contradiction.

(ii) *If 0 ≤ n < q − m_0 then b_n < t.* First, a_n < t. Otherwise A(t) ≤ n,
so Q(λy) = Q((λ−1)t) ≤ A(t) + H < Q(y) − m_0 + H, and by (QL)
(2μ/3)(λ−1)y − c_2G < H − m_0. Also m_0 < q = Q(y) − Q(0) ≤ (4μ/3)y + c_2G, so
(2μ/3)y > (m_0 − c_2G)/2. Together
((λ−1)/2)(m_0 − c_2G) − c_2G < H − m_0, that is
(λ+1)m_0 < 2H + (λ+1)c_2G. But (λ+1)m_0 = 2H + (λ+1)(R_0 + c_2G), a
contradiction. So a_n < t ≤ T, and Q((λ−1)a_n) ≤ n + H < Q(y) + H − m_0. If
z > 0 then (QL) gives (2μ/3)z − c_2G < H − m_0. So in all cases
z ≤ (3/(2μ))max(H − m_0 + c_2G, 0). By Theorem 11,
Q(d_n) ≤ n + R_0 < Q(y) − θH − c_2G, so z' < 0, and (QL) gives
θH + c_2G < (4μ/3)|z'| + c_2G, i.e. −z' > (3/(4μ))θH. By (5.4) and (5.5),
b_n − t < 0.

There are infinitely many points, so every n ≥ 0 is an index. From (i),
P(t) ≤ q + m_0 + 1, and from (ii), P(t) ≥ q − m_0. This is Step 1.

*Step 2.* By (5.3) and Step 1 on side −s,
|V_s(t)| ≤ θ_{−s}H + R_0 + c_2G + 1 + Γ + h + 1. With
θ_{−s} ≤ 2/(λ_min+1) = 1 − 1/ρ and Γ ≤ G,

    H ≤ ρ(R_0 + (c_2+1)G + h + 2).

The right-hand side does not depend on T.

*Step 3.* Let p_n be a point of side s and take T = a_n. Then
|Q(d_n) − Q((λ−1)a_n)| ≤ |Q(d_n) − n| + |n − Q((λ−1)a_n)| ≤ R_0 + H, and
(QL) gives (2μ/3)|d_n − (λ−1)a_n| ≤ H + R_0 + c_2G. Here
d_n − (λ−1)a_n = b_n − λa_n. Finally R_0 ≤ c_h(1+B), G ≤ 1+Γ, and each of
1+B, 1+Γ, 1 is at most 1+B+Γ, B = g+|J|. ∎

**Part 3(c)** follows. If Γ < ∞, Theorem 17 gives b = λ_s a + O(1) on both
sides. If b = λ_s a + O(1) on both sides, then some K_0 bounds |b − λ_s a|
over all level-g blocks, and Theorem 15 gives Γ < ∞. The two quantitative
statements are Theorems 17 and 15. Since Γ is defined by the board and the
slopes only, whether the level-g blocks lie in bounded strips around the two
lines depends neither on g nor on the finite set J.

## 6. Bounded strips do not imply bounded counting error (part 3(b))

**Theorem 18.** Let h = 1, J = ∅, and L_e = {0} if e = 0 or ν(|e|) is even,
L_e = ∅ otherwise, where ν(m) is the exponent of 2 in m. Let
𝒜 = {m ≥ 1 : ν(m) even}.
(1) The cold positions are exactly (0,0), (a,2a) and (2a,a) with a ∈ 𝒜. So
for λ_+ = λ_− = 2 every level-0 block has b = 2a. Every row and every column
contains exactly one of them.
(2) For these slopes α_s = μ_s = 2/3, and for D_k = (4^k−1)/3 + 1, k ≥ 1,
Q_s(D_k) − (2/3)D_k = (k+1)/3. In particular Q_s(D) → ∞ and
Q_s(D) − (2/3)D is unbounded.

*Proof.* (1) For h = 1 blocks are positions. Let 𝒫 be the set named. We show
that no move joins two members of 𝒫 and that every present position outside
𝒫 has a move into 𝒫. Then induction on x+y shows that 𝒫 is the set of
positions of Grundy value 0.

The members of 𝒫 are present, because the difference is 0 or ±a, a ∈ 𝒜.
The sets 𝒜 and 2𝒜 = {m ≥ 1 : ν(m) odd} partition the positive integers. So
row x ≥ 1 contains exactly one member: (x,2x) if x ∈ 𝒜, and (x,x/2) if
x ∈ 2𝒜. Row 0 contains only (0,0). Columns are the same by symmetry. The
members (a,2a), (2a,a), (0,0) lie on the distinct diagonals a, −a, 0. So no
move joins two members.

Let (x,y) ∉ 𝒫 be present, and let y ≥ x (the other case is symmetric). If
x = 0 < y, or x = y > 0, then there is a move to (0,0). Otherwise
1 ≤ x < y and e = y−x ∈ 𝒜. If x ∈ 2𝒜, the member (x,x/2) is reached by
lowering y. If x ∈ 𝒜 and 2x < y, the member (x,2x) is reached by lowering
y. The case y = 2x is excluded, since then (x,y) ∈ 𝒫. If x ∈ 𝒜 and 2x > y,
then e < x, and subtracting (x−e,x−e) leads to (e,y−x+e) = (e,2e) ∈ 𝒫.

(2) α = (1/2)/(3/4) = 2/3 and μ = α/(2−1) = 2/3. Let
c(x) = #{1 ≤ m ≤ x : m ∈ 𝒜}. The odd m ≤ x number ⌈x/2⌉; the even members of
𝒜 are the numbers 4m' with m' ∈ 𝒜. So c(x) = ⌈x/2⌉ + c(⌊x/4⌋). The number
x_k = (4^k−1)/3 is odd and x_k = 4x_{k−1}+1, x_0 = 0. So
c(x_k) = Σ_{i=1}^k (x_i+1)/2 = Σ_{i=1}^k (4^i+2)/6 = (2/9)(4^k−1) + k/3
= (2/3)x_k + k/3. As Q_s(D) = 1 + c(D−1) for D ≥ 1,
Q_s(x_k+1) = 1 + (2/3)x_k + k/3 = (2/3)(x_k+1) + (k+1)/3. ∎

By Theorem 15 with K_0 = 0 this board has Γ ≤ 4, in agreement with 3(c).

## 7. Sublinear and general error terms (parts 4 and 5)

**Setting S(φ).** J is arbitrary, g is fixed, every row and every column has
a level-g triple, there are infinitely many points on each side, and
φ : [0,∞) → [1,∞) is a nondecreasing function such that for all points of
both sides

    |b_n − λ_s a_n| ≤ φ(a_n)   and   |n − Q_s(d_n)| ≤ φ(a_n).

For real t ≥ 0 put U_s(t) = A_s(t) − α_s t.

**Lemma 19.** In the setting S(φ), for all real t ≥ 0 and both signs:
(a) |P_s(t) − A_s(t/λ_s)| ≤ 2φ(t) + 1;
(b) |U_s(t) + U_{−s}(t/λ_{−s})| ≤ 2φ(t) + h + 2;
(c) |U_s(t) − U_s(t/Λ)| ≤ ψ(t), where ψ(t) = 4φ(t) + 2h + 4;
(d) |U_s(t)| ≤ Ū(t), where Ū(t) = 1 + Σ_{k≥0, Λ^k<t} ψ(t/Λ^k); and Ū is
nondecreasing;
(e) |Q_s(d_n) − μ_s d_n| ≤ Ū(a_n) + (1+μ_s)φ(a_n) for every n;
(f) let D ≥ 1 be an integer, x = D/(λ_s−1), y = 2x and l = 2Ū(y)/α_s + 1, and
suppose l + φ(y)/(λ_s−1) ≤ x. Then |Q_s(D) − μ_s D| ≤ c(Ū(y) + φ(y)) with c
depending only on λ_+, λ_−.

*Proof.* (a) An index n is counted by exactly one of the two numbers iff
b_n < t ≤ λ_sa_n or λ_sa_n < t ≤ b_n. In both cases a_n < t, hence
|b_n − λ_sa_n| ≤ φ(t) and t − φ(t) ≤ λ_sa_n < t + φ(t). The a_n are distinct
integers; at most 2φ(t)/λ_s + 1 of them qualify.
(b) By Lemma 12, |A_s(t) + P_{−s}(t) − t| ≤ h+1. With (a) for −s,
|A_s(t) + A_{−s}(t/λ_{−s}) − t| ≤ 2φ(t) + h + 2, and
α_st + α_{−s}t/λ_{−s} = t.
(c) Use (b) at t for s and at t/λ_{−s} for −s, and subtract.
(d) For 0 ≤ t ≤ 1, A_s(t) ∈ {0,1} and 0 ≤ α_st ≤ 1, so |U_s(t)| ≤ 1. For
t > 1 iterate (c) until the argument is at most 1. Each term of the sum and
the set of k over which it runs grow with t.
(e) n = A_s(a_n) = α_sa_n + U_s(a_n), so
|Q_s(d_n) − α_sa_n| ≤ φ(a_n) + Ū(a_n); and
μ_sd_n = α_sa_n + μ_s(b_n − λ_sa_n).
(f) If t ≥ 0 and t+l ≤ y, then
A_s(t+l) − A_s(t) ≥ α_sl − 2Ū(y) = α_s > 0, so some a_n lies in [t,t+l).
Write φ for φ(y).
Take t = x + φ/(λ_s−1). Then t+l ≤ 2x = y. The point found satisfies
d_n = (λ_s−1)a_n + (b_n − λ_sa_n) ≥ (D+φ) − φ = D and
d_n ≤ D + 2φ + (λ_s−1)l.
Take t = x − φ/(λ_s−1) − l ≥ 0. The point found, with index n', satisfies
D − 2φ − (λ_s−1)l ≤ d_{n'} ≤ (D−φ) + φ = D.
As Q_s is nondecreasing, Q_s(d_{n'}) ≤ Q_s(D) ≤ Q_s(d_n). By (e) at n and n'
(both a_n, a_{n'} ≤ y),
|Q_s(D) − μ_sD| ≤ Ū(y) + (1+μ_s)φ + μ_s(2φ + (λ_s−1)l), and l is at most
2Ū(y)/α_s + φ. ∎

**Theorem 20 (part 4).** Let J be finite and g ≥ 0. Then
Q_s(D) = μ_sD + o(D) for both signs iff b = λ_sa + o(a) on both sides.

*Proof.* (⇒) Then Δ(T) = o(T), and Theorem 13 gives |b − λ_sa| = o(b) as
b → ∞. So b ≤ 2λ_sa for all blocks with b large, and |b − λ_sa| = o(a) as
a → ∞ (b ≥ a).
(⇐) For real t ≥ 0 let η(t) be the maximum of 1 and all |b − λ_sa| over the
level-g blocks of both sides with a ≤ t; there are finitely many such
blocks by Lemma 4. η is nondecreasing and η(t) = o(t). By Lemma 6(b), Lemma 9
and Theorem 11 the setting S(φ) holds with φ = η + R_0. So ψ(t) = o(t): for
every ε > 0 there is C_ε with ψ(t) ≤ εt + C_ε for all t ≥ 0. Then
Ū(t) ≤ 1 + εtΛ/(Λ−1) + C_ε(1 + log_Λ max(t,1)), so limsup Ū(t)/t ≤ εΛ/(Λ−1)
for every ε, i.e. Ū(t) = o(t). In Lemma 19(f), y = 2D/(λ_s−1), so Ū(y) and
φ(y) are o(D); the condition there holds for large D, and it gives
Q_s(D) − μ_sD = o(D). ∎

**Theorem 21 (part 5).** Let F be nondecreasing on N with F ≥ 1,
F(T) = o(T), F(2T) = O(F(T)), let M(T) = O(F(T)), and let g ≥ 0.
(a) If Q_s(D) = μ_sD + O(F(D)) for both signs, then every row and every
column contains a level-g block, and b = λ_sa + O(F(a)) on both sides.
(b) Suppose conversely that every row and every column contains a level-g
block and that b = λ_sa + O(F(a)) on both sides. If in addition

    Σ_{k≥0, Λ^k≤T} F(⌈T/Λ^k⌉) = O(F(T)),                              (G)

then Q_s(D) = μ_sD + O(F(D)) for both signs.
(c) F(T) = max(1,T)^c with 0 < c < 1 satisfies all conditions on F
including (G).
(d) For F = 1 the implication (b) without (G) fails in general.

*Proof.* From the doubling property, for each constant A ≥ 1 there is A'
with F(T') ≤ A'F(T) whenever T ≥ 1 and T' ≤ AT.                       (7.1)

(a) As F(D) = o(D) and μ_s > 0, liminf Q_s(T)/T = μ_s > 0; and M(T) = o(T).
Lemma 6(c) gives the rows and columns. As F is nondecreasing,
Δ(T) = O(F(T)). As F ≥ 1, Corollary 14 gives |b − λ_sa| ≤ C_1F(b). Since
F(b) = o(b), there is C_2 with b ≤ 2λ_sa + C_2 for all level-g blocks. For
a ≥ 1, (7.1) gives F(b) ≤ C_3F(a). On each side at most one block has a = 0,
and it is absorbed by the constant.

(b) There are infinitely many points on each side. To see this let π(i) be
the column of the level-g triple of row i; π is injective by Lemma 4. If
there were only finitely many + points, there would be an i_0 with
π(i) ≤ i−1 for all i ≥ i_0. Choose n ≥ i_0 larger than all of
π(0),...,π(i_0−1). Then the n+1 rows 0,...,n would have their level-g triples
in the n columns 0,...,n−1, which is impossible. For the − side transpose.

Let p_n be a point of the + side and T = b_n. By Lemma 3 the triples in the
square max(i,j) ≤ T have the same values in the game with J_T, which is
finite. A row i < a_n contributes to the index n iff its level-g column is
≥ i. In both games row i has exactly one level-g triple (by hypothesis,
respectively by Lemma 6(b)), and whether that triple is at a column < i is
decided inside the square. So p_n has the same index n in both games.
Theorem 11 for the game with J_T gives
|n − Q_+(d_n)| ≤ c_h(1 + g + M(b_n)) = O(F(b_n)). By transposition the same
holds on the − side. Since b_n = λ_sa_n + O(F(a_n)) = O(a_n) for a_n ≥ 1,
(7.1) gives |n − Q_s(d_n)| = O(F(a_n)); the point with a_n = 0, if any, is
absorbed by the constant. So the setting S(φ) holds with φ(t) = C_4F(⌈t⌉),
C_4 ≥ 1, and ψ(t) ≤ C_5F(⌈t⌉). For t > 0 put T = ⌈t⌉. If Λ^k < t then
Λ^k ≤ T and F(⌈t/Λ^k⌉) ≤ F(⌈T/Λ^k⌉). So (G) gives Ū(t) = O(F(⌈t⌉)). In Lemma
19(f), ⌈y⌉ = O(D), so by (7.1) Ū(y) + φ(y) = O(F(D)) = o(D); the condition
there holds for large D, and it gives |Q_s(D) − μ_sD| = O(F(D)). Finitely
many D are absorbed by the constant, as F ≥ 1.

(c) F is nondecreasing, F ≥ 1, F(T) = o(T), F(2T) ≤ 2^cF(T). For Λ^k ≤ T we
have ⌈T/Λ^k⌉ ≤ 2T/Λ^k, so the sum in (G) is at most
2^cT^c Σ_k Λ^{−ck} = 2^cT^c/(1−Λ^{−c}).

(d) F = 1 is nondecreasing with F ≥ 1, F(T) = o(T), F(2T) = O(F(T)). On the
board of Theorem 18 with J = ∅, g = 0, λ_± = 2, every row and column contains
a level-0 block and b = 2a exactly, but Q_s(D) − (2/3)D is unbounded. ∎

## 8. The full board, decidability, and the example (parts 6, 7, 8)

On the full board Q_s(D) = hD for integers D ≥ 0.

**Lemma 22 (slopes).** The only real numbers λ_+, λ_− > 1 with
μ_+ = μ_− = h are λ_+ = λ_− = λ := (1+√(1+4h²))/(2h). For them Δ = 0. The
number λ is irrational, and λ − 1 > 1/(2h).

*Proof.* Suppose μ_+ = μ_− = h. Then α_s = h(λ_s−1) and
β_{−s} = μ_{−s}(1−1/λ_{−s}) = h(1−1/λ_{−s}). So α_s + β_{−s} = 1 reads

    h(λ_+−1) + h(1−1/λ_−) = 1   and   h(λ_−−1) + h(1−1/λ_+) = 1.

Subtracting, 0 = (λ_+−λ_−) + (1/λ_+ − 1/λ_−) = (λ_+−λ_−)(1 − 1/(λ_+λ_−)). As
λ_+λ_− > 1, λ_+ = λ_− =: λ. Then h(λ − 1/λ) = 1, i.e. hλ² − λ − h = 0, whose
only positive root is the number stated. Conversely for
λ_+ = λ_− = λ with hλ² − λ − h = 0 we get α = (1−1/λ)/(1−1/λ²) = λ/(λ+1) and
μ = λ/(λ²−1) = h. Then Q_s(D) − μ_sD = 0. Since
(2h)² < 1+4h² < (2h+1)², the root √(1+4h²) is irrational, so λ is too, and
λ > (1+2h)/(2h). ∎

From now on λ is this number, λ_+ = λ_− = λ. Corollary 14 becomes
|b − λa| ≤ C(1 + g + M(b)) for all level-g blocks of the full board.

**Theorem 23 (part 6).** Let f ≥ 0 be nondecreasing and integer valued on N.
On the full board:
(a) if f is bounded, then for every J with M ≤ f and every g the positions of
value g lie at bounded distance from the two lines y = λx, x = λy;
(b) if f(R) = o(R), then for every J with M ≤ f and every g the slopes of
the positions of value g converge to λ;
(c) if f is unbounded, there is a symmetric J with M ≤ f such that for every
g the distances of the positions of value g from the union of the two lines
are unbounded;
(d) if f(R) is not o(R), there is a symmetric J with M ≤ f and a κ > 0 such
that for every g there are infinitely many positions of value g with
|slope − λ| ≥ κ.

*Proof.* (a) |J| ≤ sup f < ∞, since M(R) ≤ sup f for all R. By Corollary 14,
|b − λa| is bounded; use (4.1).
(b) M(b) = o(b), so |b − λa| = o(b), hence b ≤ 2λa for large b and
b = λa + o(a). By (4.1) the larger coordinate minus λ times the smaller one
is o(smaller coordinate).

(c), (d): *Construction.* Fix a sequence g_1, g_2, ... in which every g ∈ N
occurs infinitely often. We build finite symmetric sets
∅ = J_0 ⊆ J_1 ⊆ ..., integers 1 ≤ R_1 < R_2 < ... and witnesses. At stage m
write g = g_m, and consider the game with the finite set J_{m−1}; put
B = g + |J_{m−1}|.

*Choice of R = R_m.* By Theorem 11(1), for each c ∈ {0,...,h−1} the label
(0,c) is occupied by exactly one level-g triple (p_c,p_c,c) of the game with
J_{m−1}. Choose R so large that
- R > R_{m−1} (if m > 1), and R exceeds both coordinates of every earlier
  witness block;
- f(R) ≥ max(4|J_{m−1}|, 8h);
- R > 4h·max_c p_c, and (R+1)/(2h+1) − (h+1)B − h > h.

This is possible because f is nondecreasing and unbounded (in case (d) f is
unbounded too). In case (d) fix ε ∈ (0,1] such that f(R) ≥ εR for infinitely
many R, and choose R among these. Put w = ⌊min(f(R),R)/(16h)⌋.

*Choice of the row.* By Lemma 9 for the game with J_{m−1}, more than h of the
R+1 rows 2R,...,3R have their level-g triple at a column ≥ the row. At most h
of these triples lie on diagonal 0. So we can choose a row i ∈ [2R,3R] whose
level-g triple is at a column > i.

*New vectors.* Let J_m consist of J_{m−1}, of all pairs (i−p_c, j−p_c) with
0 ≤ c < h and j an integer with |j − λi| ≤ w, and of the transposes of these
pairs. We have w ≤ R/(16h) ≤ i/(32h) and p_c < R/(4h) ≤ i/(8h). With
λ − 1 > 1/(2h),

    i − p_c > 0,   j − p_c ≥ λi − w − p_c > i + i/(2h) − i/(32h) − i/(8h) > i.
                                                                      (8.1)
So all new components are positive integers, and every new vector has its
larger component > i ≥ 2R.

*Claim.* In the game with J_m the level-g triple of row i is at a column
j_1 > i with |j_1 − λi| > w. By (8.1) the sets J_{m−1} and J_m have the same
truncation at T = i. By Lemma 3 the values in the square max(i',j') ≤ i are
the same in both games. So (p_c,p_c,c) is still a level-g triple for each c
(p_c < i), and row i has no level-g triple at a column ≤ i. As J_m is finite,
row i has a level-g triple (i,j_1,c), and j_1 > i. If |j_1 − λi| ≤ w, then
(i−p_c, j_1−p_c) ∈ J_m, and this jump leads from (i,j_1,c) to the triple
(p_c,p_c,c), which is on the full board and has value g; so
v(i,j_1,c) ≠ g, a contradiction. The block (i,j_1) is the witness of stage m.

*The limit.* Let J = ∪J_m; it is symmetric. A vector added at a stage m' > m
has larger component > R_{m'}, and R_{m'} exceeds j_1, the larger coordinate
of the witness of stage m. So J and J_m have the same truncation at T = j_1,
and by Lemma 3 the witness of stage m is a level-g_m block of the game with J.

*The allowance.* At stage m at most 2h(2w+1) ≤ f(R_m)/4 + 2h ≤ f(R_m)/2
vectors are added, and |J_{m−1}| ≤ f(R_m)/4. So |J_m| ≤ f(R_m). All vectors
added at stages ≥ m have larger component > R_m. So for
R_m ≤ R' < R_{m+1} we get M(R') ≤ |J_m| ≤ f(R_m) ≤ f(R'), and M(R') = 0 for
R' < R_1. Hence M ≤ f.

*Conclusion.* Fix g. It is treated at infinitely many stages. Its witnesses
(i,j_1) satisfy i ≥ 2R_m → ∞, i < j_1 and |j_1 − λi| > w.
Case (c): min(f(R_m),R_m) → ∞, so w → ∞. By (4.1) the positions (x,y) of
value g in the witness blocks have |y − λx| ≥ hw − (h−1)λ → ∞, and since
x < y, λy − x > (λ−1)y → ∞. So their distances from both lines are
unbounded.
Case (d): w ≥ εR_m/(16h) − 1 ≥ εi/(48h) − 1. By (4.1), with x < h(i+1),
|y/x − λ| ≥ (h(εi/(48h) − 1) − (h−1)λ)/(h(i+1)), which tends to ε/(48h) as
i → ∞. So κ = ε/(50h) works for all large stages of g. ∎

Part 6 follows from Lemma 22 and Theorem 23: for cold positions take g = 0 in
(a), (b); if f is unbounded, respectively not o(R), the one symmetric J of
(c), respectively (d), violates the conclusion on every level g ≥ 0, in
particular on level 0.

**Theorem 24 (part 7).** There is an algorithm that, given h = 2^k, a finite
J, an integer g ≥ 0 and a finite Boolean combination Φ of linear
inequalities with rational coefficients, decides whether some position
(x,y) of the full board with Grundy value g satisfies Φ.

*Proof.* Every linear inequality or equation is a Boolean combination of
atoms αx + βy ≤ γ with rational α, β, γ, so we may assume that Φ is built
from such atoms. Let C be the constant of Theorem 13 for λ_± = λ (here
μ_min = h) and let C_1 be a computed rational number with
C_1 ≥ hC(1+g+|J|) + (h−1)λ. By Theorem 13, Δ = 0 and (4.1), every position of
value g satisfies |y − λx| ≤ C_1 if x ≤ y, and |x − λy| ≤ C_1 if y ≤ x.

Take an atom with (α,β) ≠ (0,0). As λ is irrational and α, β are rational,
σ_+ = α + βλ and σ_− = αλ + β are not zero, and positive rational lower
bounds for |σ_±| can be computed by approximating λ closely enough. For
positions of value g with x ≤ y, αx + βy = σ_+x + β(y−λx) differs from σ_+x
by at most |β|C_1. So if x > X_+ := (|γ|+|β|C_1)/|σ_+|, then αx+βy−γ has the
sign of σ_+, and the atom is true iff σ_+ < 0. Likewise for y ≤ x and
y > X_− := (|γ|+|α|C_1)/|σ_−| the atom is true iff σ_− < 0. An atom with
α = β = 0 has a constant truth value. Compute a rational X ≥ 0 at least as
large as all these thresholds of all atoms. Let Φ_+ and Φ_− be the truth
values obtained from Φ by replacing each atom by its eventual truth value on
the positions with x ≤ y, respectively y ≤ x.

If Φ_+ is true, answer yes. This is right: by Lemma 9 there are infinitely
many + points of level g, at most h of them on diagonal 0, so there is a
level-g block (i,j) with i < j and hi > X; a position (x,y) of value g in it
has X < x < y, and Φ holds there. If Φ_− is true, answer yes for the same
reason on the − side. If both are false, then every position of value g that
satisfies Φ has min(x,y) ≤ X, hence max(x,y) ≤ λX + C_1. Compute the Grundy
values on this finite square by their recursion and test Φ at all positions
of value g in it. ∎

**Part 8.** Let h = 1, L_e = {0} for all e ≤ 0 and all positive even e, and
L_e = ∅ for positive odd e. Then Q_+(D) = ⌈D/2⌉ and Q_−(D) = D for integers
D ≥ 0. Take λ_+ = 1+2/√3 and λ_− = √3. Then Λ = 2+√3,
1/Λ = 2−√3 and 1 − 1/Λ = √3−1. So

    α_+ = (1−1/√3)/(√3−1) = 1/√3,        μ_+ = (1/√3)/(2/√3) = 1/2;
    1/λ_+ = √3/(2+√3) = 2√3−3,
    α_− = (4−2√3)/(√3−1) = (√3−1)²/(√3−1) = √3−1,  μ_− = 1.

Hence |Q_+(D) − D/2| ≤ 1/2 and Q_−(D) − D = 0, so Δ(T) ≤ 1/2 for all T.

## 9. Where each part is proved

| Part | Proof |
|---|---|
| 1 | Corollary 14 (constant in Theorem 13) |
| 2 | Theorem 11(1) |
| 3(a) | Theorem 13 with Δ bounded |
| 3(b) | Theorem 18 |
| 3(c) | Theorems 15 and 17 |
| 4 | Theorem 20 |
| 5 | Theorem 21 |
| 6 | Lemma 22 and Theorem 23 |
| 7 | Theorem 24 |
| 8 | end of Section 8 |
