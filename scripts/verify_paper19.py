#!/usr/bin/env python3
"""Consistency checks for the formula for the number TD(K_n - F) of triangle decompositions of K_n - F.

  python -I -W error <this file>             all checks (less than a minute, needs mpmath)
  python -I -W error <this file> --recount   also recompiles count_decompositions.c and recomputes
                                             every cached exact count (a few minutes, needs a C compiler)

What is checked
  [1] exact identities between small exact counts (integer arithmetic)
  [2] the exact counts next to the main term (a finite-size comparison, printed for information only)
  [3] the telescoping identities of the edge-by-edge removal, in exact arithmetic
  [4] the two marginal relations of the local-law density, as algebra, on parity-admissible degree data
  [5] the final evaluation, from unsimplified factorials, at 145 and again at 200 or more digits
  [6] the closed form of the mean over regular graphs, and the constants in the applications
None of these checks proves an asymptotic statement.  In particular the exact counts are for n <= 16,
where the error terms are not small, and they do not determine any coefficient of size 1/n.
The script stops with a nonzero exit status at the first failure."""
import json, os, random, subprocess, sys, tempfile
from ast import literal_eval
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, log as flog, sqrt
from mpmath import mp, mpf, log, loggamma, pi, nstr

HERE = os.path.dirname(os.path.abspath(__file__))
NCHECK = 0

def check(cond, what):
    global NCHECK
    NCHECK += 1
    if not cond:
        sys.exit(f"FAILED: {what}")

def dfact(s):                      # s!! for an integer s >= -1
    r = 1
    while s > 1:
        r *= s; s -= 2
    return r

def cycles(lens, start=0):
    E = []; s = start
    for L in lens:
        E += [tuple(sorted((s+i, s+(i+1) % L))) for i in range(L)]; s += L
    return sorted(E)

def graph_data(n, E):
    nb = [set() for _ in range(n)]
    for a, b in E:
        if a == b or b in nb[a]: sys.exit("FAILED: not a simple graph")
        nb[a].add(b); nb[b].add(a)
    return nb, [len(x) for x in nb], sum(len(nb[a] & nb[b]) for a, b in E)//3

# ---------------------------------------------------------------- [1], [2] exact counts
S = {7: 30, 9: 840, 13: 1197504000, 15: 60281712691200}

EXPECTED_COUNTS_SHA256 = "50b51fbe4163c7146814907c9dbc67f3717fcfcb318e39df40d9a33fd25a15be"
EXPECTED_COUNTS_LEN = 63

def load_counts():
    import hashlib
    path = os.path.join(HERE, "data", "exact_counts.json")
    with open(path, "rb") as fh:
        data = fh.read()
    check(hashlib.sha256(data).hexdigest() == EXPECTED_COUNTS_SHA256, "exact_counts.json SHA-256 manifest guard")
    raw = json.loads(data.decode("ascii"))
    C = {}
    for key, v in raw.items():
        n, E = key.split("|"); C[int(n), tuple(sorted(tuple(e) for e in literal_eval(E)))] = int(v)
    check(len(C) == EXPECTED_COUNTS_LEN, f"exact_counts.json key count ({len(C)} == {EXPECTED_COUNTS_LEN})")
    return C

def recount(C):
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "count")
        subprocess.run(["cc", "-O2", "-o", exe, os.path.join(HERE, "count_decompositions.c")], check=True)
        def one(item):
            (n, E), v = item
            text = " ".join(map(str, [n, len(E)] + [x for e in E for x in e]))
            return int(subprocess.run([exe], input=text, capture_output=True, text=True, check=True).stdout) == v
        with ThreadPoolExecutor(os.cpu_count() or 4) as ex:
            ok = list(ex.map(one, C.items()))
    check(all(ok), "recount"); print(f"    recomputed {len(ok)} of {len(C)} cached counts: all agree")

def exact_identities(C):
    def td(n, E):
        k = n, tuple(sorted(E))
        check(k in C, f"cached count for n={n}, {len(E)} edges"); return C[k]
    for n in (7, 9):
        check(td(n, []) == S[n], f"S_{n}")
    check(td(12, [(2*i, 2*i+1) for i in range(6)])*dfact(11) == S[13], "one point removed")
    print("    TD(K_12 - perfect matching) * 11!! = S_13")
    # two points removed: S_{n+2} = n * sum over ordered disjoint perfect matchings P,Q of n-1 points of TD(K_n - P - Q)
    for n in (7, 11, 13):
        tot = pairs = 0
        for p in partitions(n-1):
            cnt = factorial(n-1)
            for L in p: cnt //= 2*L
            for mult in Counter(p).values(): cnt //= factorial(mult)
            cnt *= 2**len(p); pairs += cnt; tot += cnt*td(n, cycles(p))
        r = (n-1)//2      # number of ordered disjoint pairs, by inclusion and exclusion over common edges
        check(pairs == dfact(n-2)*sum((-1)**j*comb(r, j)*dfact(n-2-2*j) for j in range(r+1)), "number of pairs")
        check(n*tot == S[n+2], f"two points removed, n={n}")
        print(f"    n * sum of TD(K_{n} - P - Q) over {pairs} ordered disjoint pairs P,Q = S_{n+2}")
    tri = [(0, 1), (0, 2), (1, 2)]; two = cycles([3, 3]); bow = sorted(tri + [(0, 3), (0, 4), (3, 4)])
    for n in (9, 13):
        P2 = Q(n-7, (n-2)*(n-4)*(n-5))
        check(td(n, two) == S[n]*P2, "two disjoint blocks"); check(td(n, bow) == S[n]*Q(1, (n-2)*(n-4)), "two meeting blocks")
    print("    TD(K_n - 2K_3) and TD(K_n - bowtie) agree with the exact two-block probabilities, n = 9, 13")

def partitions(total, lo=4):       # into even parts >= 4
    if total == 0: yield ()
    for a in range(lo, total+1, 2):
        if total-a == 0 or total-a >= a:
            for rest in partitions(total-a, a): yield (a,)+rest

def main_term(n, m, s2, t3):       # float version of the logarithm of the main term
    c = 1/12+flog(2)/2; C0 = 19/72+flog(1.5)/2
    return n*(n-1)/6*(flog(n)-2)+c*n+C0-m/3*flog(n)+s2/(4*n)-m*m/(3*n*n)-t3/n

def compare_counts(C):
    groups = {}
    for (n, E), v in C.items():
        if not E: continue
        _, d, t3 = graph_data(n, E); dd = set(d)
        name = (f"n={n}, {len(E)} edges, " + (f"{d[0]}-regular" if len(dd) == 1 else "irregular"))
        groups.setdefault(name, []).append(flog(v)-main_term(n, len(E), sum(x*x for x in d), t3))
    print("    log TD minus log of the main term (finite-size differences, not fits):")
    for name in sorted(groups):
        r = groups[name]; print(f"      {name:28s} {len(r):3d} graphs   min {min(r):+.4f}   max {max(r):+.4f}")

# ---------------------------------------------------------------- [3] telescoping
def telescoping(C):
    K4 = [(a, b) for a, b in combinations(range(4), 2)]
    graphs = [E for (_, E) in C if E] + [tuple(cycles([4])), tuple(K4), tuple(K4[1:])]
    rng = random.Random(19); trials = 0
    for E in graphs:
        n = 16; nb0, phi, t3 = graph_data(n, E); M = len(E)
        d0 = [rng.randrange(3, 9) for _ in range(n)]
        if sum(d0) % 2: d0[0] += 1
        for _ in range(200):
            order = list(E); rng.shuffle(order)
            nb = [set(x) for x in nb0]; d = d0[:]; D = sum(d); num = den = 1; tot = 0
            for t, (a, b) in enumerate(order, 1):
                nb[a].discard(b); nb[b].discard(a); d[a] += 1; d[b] += 1; D += 2
                num *= d[a]*d[b]; den *= D
                tot += n*(1+len(nb[a])+len(nb[b])-len(nb[a] & nb[b]))-2*(M-t)
            pr = 1
            for v in range(n): pr *= factorial(d0[v]+phi[v])//factorial(d0[v])
            check(num == pr and den*dfact(sum(d0)) == dfact(sum(d0)+2*M), "factorial products")
            check(tot == n*(M+sum(comb(x, 2) for x in phi)-t3)-M*(M-1), "correction sum"); trials += 1
    print(f"    {trials} random deletion orders of {len(graphs)} graphs: products and correction sums exact")

# ---------------------------------------------------------------- [4] marginal relations
class Density:
    """The density M(S)(1+Psi(S)/N) of the local law for a forbidden graph F and free degrees d."""
    def __init__(self, F, d, triangles=True):
        self.F, self.d, self.N, self.tri = F, d, len(d), triangles
        self.D = sum(d); self.h = self.D/self.N; self.sig = [x-self.h for x in d]
        self.phibar = sum(map(len, F))/self.N
        self.beta = sum(s*s for s in self.sig)/self.D; self.gamma = -0.25-self.beta/(2*self.h)
    def __call__(self, blocks, free):
        G, e = {}, Counter()
        def add(a, b):
            if a == b or b in self.F[a] or b in G.get(a, ()): sys.exit("FAILED: incompatible prescription")
            G.setdefault(a, set()).add(b); G.setdefault(b, set()).add(a)
        for t in blocks:
            for a, b in combinations(t, 2): add(a, b)
        for a, b in free: add(a, b); e[a] += 1; e[b] += 1
        nf, nb, h = len(free), len(blocks), self.h
        M = 1/(self.N**nb*self.D**nf)
        psi = nf/2+(nf*nf-nf*self.beta**2)/h+(1.5-h)*nb-self.phibar*(nf+nb)
        s = {v: self.sig[v]-e[v] for v in G}
        for v, x in G.items():
            for i in range(e[v]): M *= self.d[v]-i
            g = len(x)
            psi += self.gamma*(e[v]**2-2*self.sig[v]*e[v])+g*(g-1)/4-g*s[v]/2+len(self.F[v])*(g+e[v])/2
        for a in G:
            for b in G[a]:
                if a < b:
                    psi -= s[a]*s[b]/h
                    if self.tri:
                        for w in (G[a] | self.F[a]) & (G[b] | self.F[b]): psi -= 1/(1+(w in G[a])+(w in G[b]))
        return M*(1+psi/self.N)

def marginals():
    print("        N   k  Delta  X     scale   N*residual: pair   block   (block, triangle term dropped)")
    for N, k, De, X in ((2001, 16, 4, 2), (10001, 30, 4, 2), (40001, 60, 4, 2), (60001, 60, 8, 3)):
        rng = random.Random(5); F = [set() for _ in range(N)]
        def add(a, b):
            if a != b and b not in F[a] and len(F[a]) < De and len(F[b]) < De: F[a].add(b); F[b].add(a)
        for i in range(0, N-6, 7):
            for a, b in rng.sample(list(combinations(range(i, i+5), 2)), 7): add(a, b)
        for _ in range(N): add(rng.randrange(N), rng.randrange(N))
        # free degrees with d_v + deg_F(v) = N-1 mod 2 and 6 | N(N-1) - sum(d_v + deg_F(v))
        d = [k+rng.choice([-1, 1]) if (k+len(F[v])-(N-1)) % 2 else k+rng.choice([-2, 0, 0, 2] if X > 2 else [0]) for v in range(N)]
        for v in range(N):
            if (N*(N-1)-sum(d)-sum(map(len, F))) % 6 == 0: break
            if d[v] <= k-1: d[v] += 2
        check(all((d[v]+len(F[v])-(N-1)) % 2 == 0 for v in range(N)), "parity")
        check((N*(N-1)-sum(d)-sum(map(len, F))) % 6 == 0, "number of blocks is an integer")
        H, H0 = Density(F, d), Density(F, d, False)
        check(max(map(abs, H.sig)) <= X, "actual spread of the free degrees")
        scale = X*De/H.h+H.h**2/N; w = [0.0, 0.0, 0.0]; done = 0
        while done < 2:
            i = 7*rng.randrange(N//7-1); j = next((x for x in range(i+1, i+5) if x not in F[i] and F[i] & F[x]), None)
            if j is None: continue
            p = [x for x in rng.sample(range(N), 9) if x not in (i, j)]
            if any(b in F[a] for a, b in combinations(p[:4]+[i, j], 2)): continue
            done += 1
            for B, E in (([], []), ([(i, p[0], p[1])], [(j, p[2])]), ([(p[0], p[1], p[2])], [(i, p[0]), (j, p[0]), (j, p[3])])):
                G = {}
                for a, b in [q for t in B for q in combinations(t, 2)]+E:
                    G.setdefault(a, set()).add(b); G.setdefault(b, set()).add(a)
                ex = lambda v: G.get(v, set()) | F[v] | {v}
                ei, ej = ex(i), ex(j)
                r = d[i]-sum(i in x for x in E)
                w[0] = max(w[0], N*abs(sum(H(B, E+[(i, l)]) for l in range(N) if l not in ei)/(r*H(B, E))-1))
                for q, Z in ((1, H), (2, H0)):
                    s = sum(Z(B+[(i, j, l)], E) for l in range(N) if l not in ei and l not in ej)
                    w[q] = max(w[q], N*abs((s+Z(B, E+[(i, j)]))/Z(B, E)-1))
        print(f"    {N:6d} {k:3d} {De:4d} {X:4d}  {scale:8.3f}   {w[0]:16.4f} {w[1]:8.4f}   {w[2]:8.4f}")
        check(w[0] <= scale and w[1] <= scale, "marginal relations at the stated scale")
        check(w[2] >= 1, "the triangle term is needed")

# ---------------------------------------------------------------- [5] final evaluation
def lodd(s):  return loggamma(s+1)-loggamma(s/2+1)-(s/2)*log(2)      # log (s-1)!!, s even
def leven(s): return (s/2)*log(2)+loggamma(s/2+1)                    # log s!!, s even
def log_packings(N, I):            # main term for the number of packings with I blocks
    B = N*(N-1)/6; q = I/B
    f = (q-log(1+q))/2-q**2/12
    g = (q**4/4+5*q**3/6-9*q**2/2+15*q/2+mpf(27)/2*(1/(1+q)-1)-2*(1/(1+q)**3-1))/6+log(1-q**2)
    return -loggamma(I+1)+I*log(N*(N-1)*(N-2)/6)+3*(loggamma(B+1)-loggamma(B-I+1)-I*log(B))+(N+1)*f+g
def closed_form(n, m, s2, t3):
    if isinstance(m, Q): m = mpf(m.numerator)/m.denominator
    n = mpf(n); c = mpf(1)/12+log(2)/2; C0 = mpf(19)/72+log(mpf(3)/2)/2
    return n*(n-1)/6*(log(n)-2)+c*n+C0-mpf(m)/3*log(n)+mpf(s2)/(4*n)-mpf(m)**2/(3*n**2)-mpf(t3)/n

def ledger(n, k, reserve, classes, m, s2, t3, t3_ind):
    """log[(N)_mu * c(pi) * |Omega(F[V],d)|] minus the closed form, all main terms unsimplified.
    reserve: {a: number of reserve points of degree a}; classes: {(d, phi): number of points of V}."""
    N = n-k; mu = k*(k-1)//2; rho = sum(a*x for a, x in reserve.items()); M = m-rho
    sup = {a: n-2*k+1-a for a in reserve}; D0 = sum(d*x for (d, _), x in classes.items()); D1 = D0+2*M
    check(sum(classes.values()) == N and sum(reserve.values()) == k, "number of points")
    check(D0 == sum(sup[a]*x for a, x in reserve.items()), "sum of the supports")
    check(sum(p*x for (_, p), x in classes.items()) == 2*M, "induced degree sum")
    check(all((d+p-(N-1)) % 2 == 0 for d, p in classes) and all(L % 2 == 0 for L in sup.values()), "parities")
    check((n*(n-1)//2-m) % 3 == 0 and (N*(N-1)-D1) % 6 == 0, "divisibility"); I = (N*(N-1)-D1)//6
    V = sum(x*(Q(d+p)-Q(D1, N))**2 for (d, p), x in classes.items())       # exact variance of the final list
    N_, D0_, D1_, I_, M_ = map(mpf, (N, D0, D1, I, M)); h = D1_/N_; V_ = mpf(V.numerator)/V.denominator
    col = (sum(x*loggamma(mpf(d+1)) for (d, _), x in classes.items())+sum(x*lodd(mpf(sup[a])) for a, x in reserve.items())
           -lodd(D0_)+mpf(k-1)/4)
    rem = (sum(x*(loggamma(mpf(d+p+1))-loggamma(mpf(d+1))) for (d, p), x in classes.items())+leven(D0_)-leven(D1_)
           +(M_+sum(x*comb(p, 2) for (_, p), x in classes.items())-M_**2/N_-t3_ind)/N_)
    pin = (log_packings(N_, I_)+(N_-1)*log(2)+loggamma(D1_+1)-D1_*log(N_)
           -sum(x*loggamma(mpf(d+p+1)) for (d, p), x in classes.items())+(h+1)/4-V_/(4*N_)-V_**2/(4*N_**2*h**2))
    return col+rem+pin+loggamma(N_+1)-loggamma(N_-mu+1)-closed_form(n, m, s2, t3)

def empty_host(e, k):
    n = 10**e+3; mu = k*(k-1)//2
    return ledger(n, k, {0: k}, {(k-2, 0): mu, (k, 0): n-k-mu}, 0, 0, 0, 0)

def mixed_host(e, k, r):
    """F = (5p+1) K_3 + 3p K_5 on n = 30p+3 points, p = 10^(125e); r reserve points in different triangles,
    k-r in different copies of K_5, all prescribed third points in untouched triangles."""
    p = 10**(125*e); n = 30*p+3; mu = k*(k-1)//2; m = 45*p+3
    cl = {(k-1, 1): 2*r, (k-1, 3): 4*(k-r), (k-2, 2): mu, (k, 2): 3*(5*p+1-r)-mu, (k, 4): 5*(3*p-k+r)}
    cl = {a: x for a, x in cl.items() if x}
    s2 = 4*(15*p+3)+16*15*p; t3 = 35*p+1
    return ledger(n, k, {a: x for a, x in ((2, r), (4, k-r)) if x}, cl, m, s2, t3, t3-r-6*(k-r))

def stable(fun, dps):              # evaluate at two precisions and require agreement
    mp.dps = dps; a = fun(); mp.dps = dps+55; b = fun()
    check(abs(a-b) < mpf(10)**(-60), "precision"); return b

def evaluation():
    print("    F empty, n = 10^e+3, 145 digits (repeated with 200):")
    for e in (12, 18, 24, 30):
        for k in (100, 1000):
            if k**4 > 10**e: continue
            x = stable(lambda: empty_host(e, k), 145)
            print(f"      n = 10^{e}+3, k = {k:5d}: difference {nstr(x, 12)}")
            check(abs(x) <= mpf(k)**4/(7*mpf(10)**e), "empty host")
    print("    F = (5p+1)K_3 + 3pK_5, n = 30p+3, p = 10^(125e), k = 10^e, r reserve points in triangles:")
    for e in (1, 2, 3):
        k = 10**e; vals = [stable(lambda: mixed_host(e, k, r), 250*e+110) for r in (0, k//2, k)]
        print(f"      k = {k:5d}, r = 0, k/2, k: difference " + ", ".join(nstr(x, 12) for x in vals))
        check(max(vals)-min(vals) < mpf(10)**(-60) and all(-2 < x*k < 0 for x in vals), "mixed host")

# ---------------------------------------------------------------- [6] mean over regular graphs, applications
def applications():
    print("    a_I 2^(n-1) (nf)!! n^(-nf) e^(f(f+1)/4) against the closed form, times 36n/f^3 (leading behaviour -1):")
    for e, f in ((15, 1000), (15, 10000), (24, 10**5), (24, 10**7), (30, 10**6)):
        n = 10**e+1
        while (n-1-f) % 2 or (n*(n-1)-n*f) % 6: n += 1
        def fun():
            n_, D = mpf(n), mpf(n*f); I = mpf((n*(n-1)-n*f)//6); f_ = mpf(f)
            return (log_packings(n_, I)+(n_-1)*log(2)+leven(D)-D*log(n_)+f_*(f_+1)/4
                    -closed_form(n, Q(n*f, 2), n*f*f, 0))
        x = stable(fun, 145)
        y = x*36*mpf(n)/mpf(f)**3
        print(f"      n ~ 10^{e}, f = {f:>8d}: difference {nstr(x, 8):>16s}, scaled {nstr(y, 8)}"); check(abs(y+1) < 0.02, "mean")
    mp.dps = 60
    for g in range(1, 40):         # n/g disjoint cliques K_g: f^2/6 - t_3/n = (g-1)/6
        check(Q((g-1)**2, 6)-Q(comb(g, 3), g) == Q(g-1, 6), "cliques")
    for n in (10**6+5, 10**12+5):  # parallel classes; n = 3 mod 6
        n_ = mpf(n); check(n % 6 == 3, "order")
        x = loggamma(n_+1)-n_/3*log(6)-loggamma(n_/3+1)+closed_form(n, n, 4*n, n//3)-closed_form(n, 0, 0, 0)
        y = log(3)/2+mpf(1)/3+n_/3*(log(n_/2)-2); check(abs(x-y) < 1/n_, "parallel classes")
    for e in (6, 12):              # the one-point and two-point identities at the level of the main terms
        n = 10**e+2; n_ = mpf(n); check((n+1) % 6 in (1, 3), "order")
        x = closed_form(n+1, 0, 0, 0)-lodd(n_)-closed_form(n, mpf(n)/2, n, 0); check(abs(x) < 1/n_, "one point")
        n = 10**e+1; n_ = mpf(n); check(n % 6 in (1, 5) and (n+2) % 6 in (1, 3), "order")
        x = (closed_form(n+2, 0, 0, 0)-log(n_)-2*lodd(n_-1)+mpf(1)/2-closed_form(n, n-1, 4*(n-1), 0))
        check(abs(x) < 1/n_, "two points")
    print("    clique identity (g-1)/6, parallel-class constant, one-point and two-point main terms: agree")

if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--recount"]): sys.exit(__doc__)
    C = load_counts()
    print("[1] exact counts"); exact_identities(C)
    if sys.argv[1:]: recount(C)
    print("[2] finite comparison"); compare_counts(C)
    print("[3] telescoping"); telescoping(C)
    print("[4] marginal relations (algebra of the density, not a sample of packings)"); marginals()
    print("[5] final evaluation"); evaluation()
    print("[6] regular mean and applications"); applications()
    print(f"ALL CHECKS PASSED ({NCHECK} assertions)")
