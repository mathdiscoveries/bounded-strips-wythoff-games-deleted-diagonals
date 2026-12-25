# Target statement

Notation. N = {0,1,2,...}; XOR is bitwise exclusive or on nonnegative integers. For a set S of nonnegative integers, mex S is the least nonnegative integer not in S.

Board. Let h = 2^k with k a nonnegative integer. For every integer e let L_e be a subset of {0,...,h-1}. A position is an ordered pair (hi+r, hj+t) of nonnegative integers, where i,j are in N and 0 <= r,t < h; it is present on the board precisely when r XOR t belongs to L_{j-i}. The board on which L_e = {0,...,h-1} for every e is called the full board. For h = 1 a board is obtained from N x N by deleting arbitrary entire signed diagonals.

Game. Let J be a set of ordered pairs of positive integers (finite or infinite, symmetric or not). A move decreases either single coordinate by any positive amount, or subtracts (hu,hu) for a positive integer u, or subtracts (hu,hv) for some (u,v) in J. Only the destination has to be present and nonnegative. Play is normal: a player who cannot move loses. The Grundy value of a position is the mex of the Grundy values of the positions reachable in one move. A cold position is a position of Grundy value 0.

Blocks. Block (i,j) consists of the present positions with quotients i and j. For an integer g >= 0, a level-g block is a block that contains a position of Grundy value g. Its side is + if i <= j and - if j <= i, so a diagonal block i = j is counted on both sides. For a block write a = min(i,j) and b = max(i,j). Row i and column j mean the blocks with first quotient i and with second quotient j. An allowed diagonal label is a pair (e,c) with e an integer and c in L_e. Level g occupies the label (e,c) when, for some i, the block (i,i+e) contains a position (hi+r, h(i+e)+t) of Grundy value g with r XOR t = c; occupancy counts such blocks, not individual positions.

Counting functions. For s in {+,-} and real x >= 0 put Q_s(x) = the sum of |L_{se}| over integers e with 0 <= e < x. Assume throughout that Q_+(x) and Q_-(x) both tend to infinity. For real R >= 0 put M(R) = #{(u,v) in J : max(u,v) <= R}.

Slopes. Let lambda_+ and lambda_- be real numbers greater than 1, and write -s for the sign opposite to s. Define
alpha_s = (1 - 1/lambda_{-s}) / (1 - 1/(lambda_s lambda_{-s})),
mu_s = alpha_s/(lambda_s - 1),
Lambda = lambda_+ lambda_-,
Delta(T) = the maximum of |Q_s(D) - mu_s D| over s in {+,-} and integers 0 <= D <= T,
Gamma = the supremum of |Q_s((lambda_s - 1)t) + Q_{-s}((1 - 1/lambda_{-s})t) - t| over s in {+,-} and real t >= 0 (possibly infinite).

Asymptotic conventions. An estimate such as b = lambda_s a + O(1), + o(a) or + O(F(a)) on both sides refers to all level-g blocks of side s, for both signs s. The o is taken as the smaller coordinate a, or the variable D, T or R, tends to infinity. Implied constants may depend on the board, on J, on g, on the slopes and on F. Slope always means the larger coordinate divided by the smaller one.

Theorem. Let h = 2^k with k a nonnegative integer, let (L_e) be any family of subsets of {0,...,h-1} indexed by the integers with Q_+ and Q_- both tending to infinity, let J be any set of ordered pairs of positive integers, and fix real numbers lambda_+, lambda_- > 1. Then the following hold.

1. (Forward estimate.) There is an effective constant C depending only on h, lambda_+, lambda_- (not on the family (L_e), J or g) such that, for every g >= 0, every level-g block on side s satisfies |b - lambda_s a| <= C(1 + g + M(b) + Delta(b)).

2. (Occupancy.) If J is finite, then for every g >= 0 every allowed diagonal label is occupied by level g exactly once.

3. (Bounded error.) Let J be finite and g >= 0.
(a) If Q_s(D) = mu_s D + O(1) for both signs, then b = lambda_s a + O(1) on both sides.
(b) The converse of (a) is false in general. For h = 1, J empty, g = 0, lambda_+ = lambda_- = 2 (so mu_+ = mu_- = 2/3), and L_e = {0} when e = 0 or the exponent of 2 in |e| is even, L_e empty otherwise, every level-0 block has b = 2a exactly, while Q_s(D) - (2/3)D is unbounded.
(c) (Exact criterion.) b = lambda_s a + O(1) holds on both sides if and only if Gamma is finite. Quantitatively, there is a constant C' depending only on h, lambda_+, lambda_- with |b - lambda_s a| <= C'(1 + g + |J| + Gamma) for every level-g block of side s; and if |b - lambda_s a| <= K_0 for all level-g blocks on both sides, then Gamma <= 4K_0/(min(lambda_+,lambda_-) - 1) + h + 3. In particular, whether the level-g blocks lie in bounded strips around the two lines depends neither on g nor on the finite set J.

4. (Sublinear error.) Let J be finite and g >= 0. Then Q_s(D) = mu_s D + o(D) for both signs if and only if b = lambda_s a + o(a) on both sides.

5. (General error.) Let F be a nondecreasing function on the nonnegative integers with F >= 1, F(T) = o(T) and F(2T) = O(F(T)), let M(T) = O(F(T)), and let g >= 0. If Q_s(D) = mu_s D + O(F(D)) for both signs, then every row and every column contains a level-g block and b = lambda_s a + O(F(a)) on both sides. The reverse implication holds if in addition the sum of F(ceil(T/Lambda^k)) over integers k >= 0 with Lambda^k <= T is O(F(T)), for example for F(T) = max(1,T)^c with 0 < c < 1. It fails in general for F = 1.

6. (Full board.) On the full board the unique slopes with mu_+ = mu_- = h are lambda_+ = lambda_- = lambda = (1 + sqrt(1 + 4h^2))/(2h), and for them Delta = 0. Let f >= 0 be a nondecreasing integer-valued function on the nonnegative integers. On the full board, all J with M <= f have cold positions at bounded distance from the two lines of slope lambda if and only if f is bounded, and all J with M <= f have cold positions whose slopes converge to lambda if and only if f(R) = o(R). When f is unbounded, respectively when f(R) is not o(R), a single symmetric J with M <= f violates the respective conclusion on every Grundy level g >= 0 simultaneously.

7. (Decidability.) There is an algorithm that, given h = 2^k, a finite J, an integer g >= 0 and a finite Boolean combination of linear inequalities in x and y with rational coefficients, decides whether the full board has a position (x,y) of Grundy value g satisfying it.

8. (Example.) For h = 1, L_e = {0} for all e <= 0 and all positive even e, and L_e empty for positive odd e, the slopes lambda_+ = 1 + 2/sqrt(3) and lambda_- = sqrt(3) give mu_+ = 1/2, mu_- = 1 and Delta(T) <= 1/2 for all T.
