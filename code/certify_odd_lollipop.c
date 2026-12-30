#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

/*
 * Exact zero-libm C99 certifier over Q(sqrt(D1), sqrt(D2)) for odd-cycle lollipops
 * C_{2m+1}+P_r, even-cycle lollipops C_{2m}+P_r, and mixed/odd/even dumbbells
 * C_{L1}-P_r-C_{L2} (including r = 0 figure-eight graphs).
 *
 * Uses pure checked 128-bit integer arithmetic (no floating point, no <math.h>).
 */

__extension__ typedef __int128 i128;

#define MAX_V 20
#define MAX_E 24

typedef struct {
    i128 c0;
    i128 c1;
    i128 c2;
    i128 c12;
    i128 den; /* strictly positive */
} qfield_t;

typedef struct {
    int64_t d1; /* 0 if unused, else squarefree-positive integer > 1 */
    int64_t d2; /* 0 if unused, else distinct integer > 1 */
} qctx_t;

static void abort_overflow(const char *where) {
    fprintf(stderr, "FATAL: 128-bit integer overflow in %s\n", where);
    exit(2);
}

static i128 chk_neg(i128 a, const char *where) {
    /* Guard signed minimum negation (-2^127) */
    i128 min_val = (i128)((unsigned __int128)1 << 127);
    if (a == min_val) abort_overflow(where);
    return -a;
}

static i128 i128_abs(i128 x) {
    return x < 0 ? chk_neg(x, "abs") : x;
}

static i128 i128_gcd(i128 a, i128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static i128 chk_add(i128 a, i128 b, const char *where) {
    i128 r;
    if (__builtin_add_overflow(a, b, &r)) abort_overflow(where);
    return r;
}

static i128 chk_sub(i128 a, i128 b, const char *where) {
    i128 r;
    if (__builtin_sub_overflow(a, b, &r)) abort_overflow(where);
    return r;
}

static i128 chk_mul(i128 a, i128 b, const char *where) {
    i128 r;
    if (__builtin_mul_overflow(a, b, &r)) abort_overflow(where);
    return r;
}

static qfield_t qf_norm(qfield_t x) {
    if (x.den == 0) {
        fprintf(stderr, "FATAL: zero denominator\n");
        exit(2);
    }
    if (x.den < 0) {
        x.c0 = chk_neg(x.c0, "norm0");
        x.c1 = chk_neg(x.c1, "norm1");
        x.c2 = chk_neg(x.c2, "norm2");
        x.c12 = chk_neg(x.c12, "norm12");
        x.den = chk_neg(x.den, "norm_den");
    }
    if (x.c0 == 0 && x.c1 == 0 && x.c2 == 0 && x.c12 == 0) {
        x.den = 1;
        return x;
    }
    i128 g = i128_gcd(x.c0, x.c1);
    g = i128_gcd(g, x.c2);
    g = i128_gcd(g, x.c12);
    g = i128_gcd(g, x.den);
    if (g > 1) {
        x.c0 /= g;
        x.c1 /= g;
        x.c2 /= g;
        x.c12 /= g;
        x.den /= g;
    }
    return x;
}

static qfield_t qf_from_rat(i128 num, i128 den) {
    qfield_t r = {num, 0, 0, 0, den};
    return qf_norm(r);
}

static qfield_t qf_zero(void) {
    return qf_from_rat(0, 1);
}

static qfield_t qf_one(void) {
    return qf_from_rat(1, 1);
}

static int qf_is_zero(qfield_t x) {
    x = qf_norm(x);
    return x.c0 == 0 && x.c1 == 0 && x.c2 == 0 && x.c12 == 0;
}

static qfield_t qf_add(qfield_t a, qfield_t b) {
    i128 g = i128_gcd(a.den, b.den);
    i128 ad = a.den / g;
    i128 bd = b.den / g;
    qfield_t r;
    r.c0 = chk_add(chk_mul(a.c0, bd, "add"), chk_mul(b.c0, ad, "add"), "add");
    r.c1 = chk_add(chk_mul(a.c1, bd, "add"), chk_mul(b.c1, ad, "add"), "add");
    r.c2 = chk_add(chk_mul(a.c2, bd, "add"), chk_mul(b.c2, ad, "add"), "add");
    r.c12 = chk_add(chk_mul(a.c12, bd, "add"), chk_mul(b.c12, ad, "add"), "add");
    r.den = chk_mul(a.den, bd, "add_den");
    return qf_norm(r);
}

static qfield_t qf_sub(qfield_t a, qfield_t b) {
    b.c0 = chk_neg(b.c0, "sub0");
    b.c1 = chk_neg(b.c1, "sub1");
    b.c2 = chk_neg(b.c2, "sub2");
    b.c12 = chk_neg(b.c12, "sub12");
    return qf_add(a, b);
}

static qfield_t qf_mul(const qctx_t *ctx, qfield_t a, qfield_t b) {
    i128 d1 = (i128)ctx->d1;
    i128 d2 = (i128)ctx->d2;
    /* Keep reduction by gcd before multiplying denominators if needed */
    a = qf_norm(a);
    b = qf_norm(b);
    i128 t0 = chk_mul(a.c0, b.c0, "mul0");
    if (d1 > 0) {
        t0 = chk_add(t0, chk_mul(d1, chk_mul(a.c1, b.c1, "mul1"), "mul1d"), "mul0b");
    }
    if (d2 > 0) {
        t0 = chk_add(t0, chk_mul(d2, chk_mul(a.c2, b.c2, "mul2"), "mul2d"), "mul0c");
    }
    if (d1 > 0 && d2 > 0) {
        t0 = chk_add(t0, chk_mul(chk_mul(d1, d2, "d12"), chk_mul(a.c12, b.c12, "mul12"), "mul12d"), "mul0d");
    }

    i128 t1 = chk_add(chk_mul(a.c0, b.c1, "m1a"), chk_mul(a.c1, b.c0, "m1b"), "m1");
    if (d2 > 0) {
        i128 extra = chk_add(chk_mul(a.c2, b.c12, "m1c"), chk_mul(a.c12, b.c2, "m1d"), "m1e");
        t1 = chk_add(t1, chk_mul(d2, extra, "m1f"), "m1g");
    }

    i128 t2 = chk_add(chk_mul(a.c0, b.c2, "m2a"), chk_mul(a.c2, b.c0, "m2b"), "m2");
    if (d1 > 0) {
        i128 extra = chk_add(chk_mul(a.c1, b.c12, "m2c"), chk_mul(a.c12, b.c1, "m2d"), "m2e");
        t2 = chk_add(t2, chk_mul(d1, extra, "m2f"), "m2g");
    }

    i128 t12 = chk_add(chk_mul(a.c0, b.c12, "m12a"), chk_mul(a.c12, b.c0, "m12b"), "m12");
    t12 = chk_add(t12, chk_add(chk_mul(a.c1, b.c2, "m12c"), chk_mul(a.c2, b.c1, "m12d"), "m12e"), "m12f");

    qfield_t r;
    r.c0 = t0;
    r.c1 = d1 > 0 ? t1 : 0;
    r.c2 = d2 > 0 ? t2 : 0;
    r.c12 = (d1 > 0 && d2 > 0) ? t12 : 0;
    r.den = chk_mul(a.den, b.den, "mul_den");
    return qf_norm(r);
}

static qfield_t qf_inv(const qctx_t *ctx, qfield_t a) {
    a = qf_norm(a);
    if (qf_is_zero(a)) {
        fprintf(stderr, "FATAL: division by zero in qf_inv\n");
        exit(2);
    }
    /* Conjugate over sqrt(D2): a = X + Y*sqrt(D2), conj2 = X - Y*sqrt(D2) */
    qfield_t c2 = {a.c0, a.c1, -a.c2, -a.c12, a.den};
    qfield_t n2 = qf_mul(ctx, a, c2); /* in Q(sqrt(D1)), so c2 = c12 = 0 */
    /* Conjugate over sqrt(D1): n2 = P + Q*sqrt(D1), conj1 = P - Q*sqrt(D1) */
    qfield_t c1 = {n2.c0, -n2.c1, 0, 0, n2.den};
    qfield_t n1 = qf_mul(ctx, n2, c1); /* purely rational: n1.c0 / n1.den */
    if (n1.c0 == 0) {
        fprintf(stderr, "FATAL: zero norm in qf_inv\n");
        exit(2);
    }
    qfield_t num = qf_mul(ctx, c2, c1);
    /* Multiply num by n1.den / n1.c0 */
    qfield_t inv_rat = qf_from_rat(n1.den, n1.c0);
    return qf_mul(ctx, num, inv_rat);
}

static qfield_t qf_div(const qctx_t *ctx, qfield_t a, qfield_t b) {
    return qf_mul(ctx, a, qf_inv(ctx, b));
}

/* Exact sign of P + Q*sqrt(D1) */
static int sign_q1(i128 p, i128 q, int64_t d1) {
    if (d1 == 0 || q == 0) {
        return (p > 0) - (p < 0);
    }
    if (p == 0) {
        return (q > 0) - (q < 0);
    }
    if (p > 0 && q > 0) return 1;
    if (p < 0 && q < 0) return -1;
    i128 p2 = chk_mul(p, p, "sq_p");
    i128 dq2 = chk_mul((i128)d1, chk_mul(q, q, "sq_q"), "sq_dq");
    i128 diff = chk_sub(p2, dq2, "sq_diff");
    if (diff == 0) return 0;
    if (p > 0) return diff > 0 ? 1 : -1;
    return diff > 0 ? -1 : 1;
}

/* Exact sign of a in Q(sqrt(D1), sqrt(D2)) */
static int qf_sign(const qctx_t *ctx, qfield_t a) {
    a = qf_norm(a);
    if (qf_is_zero(a)) return 0;
    if (ctx->d2 == 0 || (a.c2 == 0 && a.c12 == 0)) {
        return sign_q1(a.c0, a.c1, ctx->d1);
    }
    int sx = sign_q1(a.c0, a.c1, ctx->d1);
    int sy = sign_q1(a.c2, a.c12, ctx->d1);
    if (sx == 0) return sy;
    if (sy == 0) return sx;
    if (sx == sy) return sx;
    /* Opposite signs: compute Z = X^2 - D2 * Y^2 in Q(sqrt(D1)) */
    qfield_t X = {a.c0, a.c1, 0, 0, 1};
    qfield_t Y = {a.c2, a.c12, 0, 0, 1};
    qctx_t sub = {ctx->d1, 0};
    qfield_t X2 = qf_mul(&sub, X, X);
    qfield_t Y2 = qf_mul(&sub, Y, Y);
    qfield_t d2Y2 = qf_mul(&sub, qf_from_rat((i128)ctx->d2, 1), Y2);
    qfield_t Z = qf_sub(X2, d2Y2);
    int sz = sign_q1(Z.c0, Z.c1, ctx->d1);
    if (sz == 0) return 0;
    return sx > 0 ? sz : -sz;
}

typedef struct {
    int n_v;
    int n_e;
    int u[MAX_E];
    int v[MAX_E];
    qfield_t c[MAX_E];
    qctx_t ctx;
    qfield_t target_R;
    char name[64];
} graph_case_t;

/* Compute h(L) in Q(sqrt(D_slot)) where slot 1 uses d1 and slot 2 uses d2. */
static qfield_t cycle_h_qf(int L, int slot) {
    if (L % 2 == 0) {
        return qf_from_rat(L / 2, 1);
    }
    qfield_t h = {1, 0, 0, 0, 2};
    if (slot == 1) h.c1 = 1;
    else h.c2 = 1;
    return qf_norm(h);
}

static qfield_t cycle_d_qf(int L, int slot) {
    if (L % 2 == 0) {
        return qf_from_rat(1, 1);
    }
    qfield_t d = {0, 0, 0, 0, 1};
    if (slot == 1) d.c1 = 1;
    else d.c2 = 1;
    return qf_norm(d);
}

static void build_lollipop(graph_case_t *g, int L, int r) {
    memset(g, 0, sizeof(*g));
    snprintf(g->name, sizeof(g->name), "C_%d+P_%d", L, r);
    if (L % 2 == 1) {
        int m = (L - 1) / 2;
        g->ctx.d1 = 4 * m * m - 1;
        g->ctx.d2 = 0;
    } else {
        g->ctx.d1 = 0;
        g->ctx.d2 = 0;
    }
    g->n_v = L + r;
    g->n_e = L + r;
    qfield_t h = cycle_h_qf(L, 1);
    qfield_t S = qf_add(qf_from_rat(r, 1), h);
    g->target_R = qf_mul(&g->ctx, S, S);

    for (int i = 0; i < L; ++i) {
        g->u[i] = i;
        g->v[i] = (i + 1) % L;
        if (L % 2 == 0) {
            g->c[i] = qf_div(&g->ctx, qf_one(), qf_mul(&g->ctx, qf_from_rat(2, 1), S));
        } else {
            int m = (L - 1) / 2;
            qfield_t d = cycle_d_qf(L, 1);
            qfield_t A = qf_mul(&g->ctx, d, S);
            if (i == m) {
                qfield_t z = qf_div(&g->ctx, qf_sub(d, qf_one()), qf_from_rat(2, 1));
                g->c[i] = qf_div(&g->ctx, z, A);
            } else {
                g->c[i] = qf_div(&g->ctx, qf_from_rat(m, 1), A);
            }
        }
    }
    int prev = 0;
    for (int k = 0; k < r; ++k) {
        int e = L + k;
        g->u[e] = prev;
        g->v[e] = L + k;
        g->c[e] = qf_div(&g->ctx, qf_one(), S);
        prev = L + k;
    }
}

static void build_dumbbell(graph_case_t *g, int L1, int r, int L2) {
    memset(g, 0, sizeof(*g));
    if (r == 0) {
        snprintf(g->name, sizeof(g->name), "C_%d.C_%d", L1, L2);
    } else {
        snprintf(g->name, sizeof(g->name), "C_%d-P_%d-C_%d", L1, r, L2);
    }

    int64_t d1 = (L1 % 2 == 1) ? (int64_t)(4 * ((L1 - 1) / 2) * ((L1 - 1) / 2) - 1) : 0;
    int64_t d2 = (L2 % 2 == 1) ? (int64_t)(4 * ((L2 - 1) / 2) * ((L2 - 1) / 2) - 1) : 0;
    int slot1 = 1;
    int slot2 = 2;
    if (d1 == 0 && d2 > 0) {
        g->ctx.d1 = d2;
        g->ctx.d2 = 0;
        slot2 = 1;
    } else if (d1 > 0 && d2 == d1) {
        g->ctx.d1 = d1;
        g->ctx.d2 = 0;
        slot2 = 1;
    } else {
        g->ctx.d1 = d1;
        g->ctx.d2 = d2;
    }

    qfield_t h1 = cycle_h_qf(L1, slot1);
    qfield_t h2 = cycle_h_qf(L2, slot2);
    qfield_t S = qf_add(qf_from_rat(r, 1), qf_add(h1, h2));
    g->target_R = qf_mul(&g->ctx, S, S);

    int e = 0;
    /* Cycle 1 vertices: 0 .. L1-1 */
    for (int i = 0; i < L1; ++i) {
        g->u[e] = i;
        g->v[e] = (i + 1) % L1;
        if (L1 % 2 == 0) {
            g->c[e] = qf_div(&g->ctx, qf_one(), qf_mul(&g->ctx, qf_from_rat(2, 1), S));
        } else {
            int m1 = (L1 - 1) / 2;
            qfield_t d1q = cycle_d_qf(L1, slot1);
            qfield_t A1 = qf_mul(&g->ctx, d1q, S);
            if (i == m1) {
                qfield_t z1 = qf_div(&g->ctx, qf_sub(d1q, qf_one()), qf_from_rat(2, 1));
                g->c[e] = qf_div(&g->ctx, z1, A1);
            } else {
                g->c[e] = qf_div(&g->ctx, qf_from_rat(m1, 1), A1);
            }
        }
        e++;
    }

    /* Cycle 2 vertices */
    int c2_nodes[MAX_V];
    if (r == 0) {
        c2_nodes[0] = 0;
        for (int i = 1; i < L2; ++i) {
            c2_nodes[i] = L1 + i - 1;
        }
        g->n_v = L1 + L2 - 1;
    } else {
        for (int i = 0; i < L2; ++i) {
            c2_nodes[i] = L1 + i;
        }
        g->n_v = L1 + L2 + (r - 1);
    }

    for (int i = 0; i < L2; ++i) {
        g->u[e] = c2_nodes[i];
        g->v[e] = c2_nodes[(i + 1) % L2];
        if (L2 % 2 == 0) {
            g->c[e] = qf_div(&g->ctx, qf_one(), qf_mul(&g->ctx, qf_from_rat(2, 1), S));
        } else {
            int m2 = (L2 - 1) / 2;
            qfield_t d2q = cycle_d_qf(L2, slot2);
            qfield_t A2 = qf_mul(&g->ctx, d2q, S);
            if (i == m2) {
                qfield_t z2 = qf_div(&g->ctx, qf_sub(d2q, qf_one()), qf_from_rat(2, 1));
                g->c[e] = qf_div(&g->ctx, z2, A2);
            } else {
                g->c[e] = qf_div(&g->ctx, qf_from_rat(m2, 1), A2);
            }
        }
        e++;
    }

    /* Bridge of length r */
    if (r == 1) {
        g->u[e] = 0;
        g->v[e] = L1;
        g->c[e] = qf_div(&g->ctx, qf_one(), S);
        e++;
    } else if (r > 1) {
        int prev = 0;
        for (int k = 0; k < r - 1; ++k) {
            int nxt = L1 + L2 + k;
            g->u[e] = prev;
            g->v[e] = nxt;
            g->c[e] = qf_div(&g->ctx, qf_one(), S);
            e++;
            prev = nxt;
        }
        g->u[e] = prev;
        g->v[e] = L1;
        g->c[e] = qf_div(&g->ctx, qf_one(), S);
        e++;
    }
    g->n_e = e;
}

/*
 * Returns 0 iff:
 *  - every conductance > 0,
 *  - sum(c_e) == 1,
 *  - grounded Laplacian is invertible,
 *  - R_eff(u, v) <= target_R for all pairs u < v,
 *  - at least one pair achieves R_eff(u, v) == target_R.
 */
static int verify_graph(const graph_case_t *g, int quiet) {
    int n = g->n_v;
    int m = g->n_e;

    qfield_t sum_c = qf_zero();
    for (int e = 0; e < m; ++e) {
        if (qf_sign(&g->ctx, g->c[e]) <= 0) {
            if (!quiet) printf("FAIL %s: non-positive conductance on edge %d\n", g->name, e);
            return 1;
        }
        sum_c = qf_add(sum_c, g->c[e]);
    }
    if (!qf_is_zero(qf_sub(sum_c, qf_one()))) {
        if (!quiet) printf("FAIL %s: sum(c) != 1\n", g->name);
        return 2;
    }

    int dim = n - 1;
    qfield_t A[MAX_V][MAX_V];
    qfield_t invA[MAX_V][MAX_V];
    for (int i = 0; i < dim; ++i) {
        for (int j = 0; j < dim; ++j) {
            A[i][j] = qf_zero();
            invA[i][j] = (i == j) ? qf_one() : qf_zero();
        }
    }
    for (int e = 0; e < m; ++e) {
        int u = g->u[e];
        int v = g->v[e];
        qfield_t ce = g->c[e];
        if (u > 0) {
            A[u - 1][u - 1] = qf_add(A[u - 1][u - 1], ce);
        }
        if (v > 0) {
            A[v - 1][v - 1] = qf_add(A[v - 1][v - 1], ce);
        }
        if (u > 0 && v > 0) {
            A[u - 1][v - 1] = qf_sub(A[u - 1][v - 1], ce);
            A[v - 1][u - 1] = qf_sub(A[v - 1][u - 1], ce);
        }
    }

    /* Exact Gauss-Jordan inversion over Q(sqrt(D1), sqrt(D2)) */
    for (int col = 0; col < dim; ++col) {
        int piv = -1;
        for (int row = col; row < dim; ++row) {
            if (!qf_is_zero(A[row][col])) {
                piv = row;
                break;
            }
        }
        if (piv < 0) {
            if (!quiet) printf("FAIL %s: singular grounded Laplacian\n", g->name);
            return 3;
        }
        if (piv != col) {
            for (int j = 0; j < dim; ++j) {
                qfield_t tmp = A[col][j];
                A[col][j] = A[piv][j];
                A[piv][j] = tmp;
                tmp = invA[col][j];
                invA[col][j] = invA[piv][j];
                invA[piv][j] = tmp;
            }
        }
        qfield_t pv = A[col][col];
        for (int j = 0; j < dim; ++j) {
            A[col][j] = qf_div(&g->ctx, A[col][j], pv);
            invA[col][j] = qf_div(&g->ctx, invA[col][j], pv);
        }
        for (int row = 0; row < dim; ++row) {
            if (row == col || qf_is_zero(A[row][col])) continue;
            qfield_t fac = A[row][col];
            for (int j = 0; j < dim; ++j) {
                A[row][j] = qf_sub(A[row][j], qf_mul(&g->ctx, fac, A[col][j]));
                invA[row][j] = qf_sub(invA[row][j], qf_mul(&g->ctx, fac, invA[col][j]));
            }
        }
    }

    qfield_t Gfull[MAX_V][MAX_V];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            if (i == 0 || j == 0) {
                Gfull[i][j] = qf_zero();
            } else {
                Gfull[i][j] = invA[i - 1][j - 1];
            }
        }
    }

    int attained = 0;
    int pairs = 0;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            qfield_t ruv = qf_sub(qf_add(Gfull[u][u], Gfull[v][v]),
                                  qf_mul(&g->ctx, qf_from_rat(2, 1), Gfull[u][v]));
            qfield_t diff = qf_sub(g->target_R, ruv);
            int s = qf_sign(&g->ctx, diff);
            if (s < 0) {
                if (!quiet) {
                    printf("FAIL %s: pair (%d,%d) exceeds target_R\n", g->name, u, v);
                }
                return 4;
            }
            if (s == 0) attained++;
            pairs++;
        }
    }

    if (attained == 0) {
        if (!quiet) printf("FAIL %s: target_R not attained by any pair\n", g->name);
        return 5;
    }

    if (!quiet) {
        printf("PASS %-14s | V=%2d E=%2d pairs=%3d | attained=%d | exact in Q(sqrt(%lld),sqrt(%lld))\n",
               g->name, n, m, pairs, attained, (long long)g->ctx.d1, (long long)g->ctx.d2);
    }
    return 0;
}

static int run_selftest(void) {
    graph_case_t g;
    int control_ok = 1;
    int mutants_rejected = 1;

    /* 1. Unsabotaged controls */
    build_lollipop(&g, 3, 1);
    if (verify_graph(&g, 1) != 0) control_ok = 0;
    build_lollipop(&g, 5, 1);
    if (verify_graph(&g, 1) != 0) control_ok = 0;
    build_dumbbell(&g, 3, 1, 5);
    if (verify_graph(&g, 1) != 0) control_ok = 0;

    if (!control_ok) {
        printf("SELFTEST FAIL: unsabotaged control failed\n");
        return 1;
    }

    /* 2a. Sabotaged mutant 1a: exact zero far-edge conductance on C_3+P_1 (rejected for c_e <= 0, rc == 1) */
    build_lollipop(&g, 3, 1);
    g.c[0] = qf_from_rat(1, 3);
    g.c[1] = qf_zero();
    g.c[2] = qf_from_rat(1, 3);
    g.c[3] = qf_from_rat(1, 3);
    if (verify_graph(&g, 1) != 1) {
        printf("SELFTEST FAIL: zero-far-edge mutant on C_3+P_1 was not rejected as non-positive\n");
        mutants_rejected = 0;
    }

    /* 2b. Sabotaged mutant 1b: near-zero positive far-edge conductance on C_3+P_1 (rejected for exceeding target_R, rc == 4) */
    build_lollipop(&g, 3, 1);
    g.c[0] = qf_from_rat(33, 100);
    g.c[1] = qf_from_rat(1, 100);
    g.c[2] = qf_from_rat(33, 100);
    g.c[3] = qf_from_rat(33, 100);
    if (verify_graph(&g, 1) != 4) {
        printf("SELFTEST FAIL: near-zero-far-edge mutant on C_3+P_1 was not rejected for diameter excess\n");
        mutants_rejected = 0;
    }

    /* 3. Sabotaged mutant 2: uniform conductance on C_3-P_1-C_5 (rc == 4) */
    build_dumbbell(&g, 3, 1, 5);
    for (int e = 0; e < g.n_e; ++e) {
        g.c[e] = qf_from_rat(1, g.n_e);
    }
    if (verify_graph(&g, 1) != 4) {
        printf("SELFTEST FAIL: uniform mutant on C_3-P_1-C_5 was not rejected for diameter excess\n");
        mutants_rejected = 0;
    }

    /* 4. Sabotaged mutant 3: suboptimal rational allocation on C_5+P_1 (rc == 4) */
    build_lollipop(&g, 5, 1);
    g.c[0] = qf_from_rat(1, 6);
    g.c[1] = qf_from_rat(1, 6);
    g.c[2] = qf_from_rat(1, 60);
    g.c[3] = qf_from_rat(1, 6);
    g.c[4] = qf_from_rat(1, 6);
    g.c[5] = qf_from_rat(19, 60);
    if (verify_graph(&g, 1) != 4) {
        printf("SELFTEST FAIL: suboptimal mutant on C_5+P_1 was not rejected for diameter excess\n");
        mutants_rejected = 0;
    }

    /* 5. Sabotaged mutant 4: C_4+P_1 just outside plateau boundary (alpha_1 = 2/3 - 1/100 < 2/3, rc == 4) */
    build_lollipop(&g, 4, 1);
    /* S = 3: c_arm1 = alpha_1 / 6 = 197/1800, c_arm2 = (2 - alpha_1)/6 = 403/1800, c_stem = 1/3 */
    g.c[0] = qf_from_rat(197, 1800);
    g.c[1] = qf_from_rat(197, 1800);
    g.c[2] = qf_from_rat(403, 1800);
    g.c[3] = qf_from_rat(403, 1800);
    g.c[4] = qf_from_rat(1, 3);
    if (verify_graph(&g, 1) != 4) {
        printf("SELFTEST FAIL: out-of-plateau mutant on C_4+P_1 was not rejected for diameter excess\n");
        mutants_rejected = 0;
    }

    if (!mutants_rejected) return 1;
    printf("SELFTEST PASS: unsabotaged controls passed and all 5 sabotaged mutants rejected.\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }

    graph_case_t g;
    int rc = 0;

    int lollipops[][2] = {
        {3, 1}, {3, 2}, {5, 1}, {5, 2}, {7, 1}, {4, 1}, {6, 2}
    };
    int n_lol = (int)(sizeof(lollipops) / sizeof(lollipops[0]));
    for (int i = 0; i < n_lol; ++i) {
        build_lollipop(&g, lollipops[i][0], lollipops[i][1]);
        if (verify_graph(&g, 0) != 0) rc = 1;
    }

    int dumbbells[][3] = {
        {3, 1, 3}, {3, 1, 5}, {5, 1, 5}, {4, 1, 5}, {4, 1, 6},
        {3, 0, 3}, {3, 0, 5}, {4, 0, 5}
    };
    int n_db = (int)(sizeof(dumbbells) / sizeof(dumbbells[0]));
    for (int i = 0; i < n_db; ++i) {
        build_dumbbell(&g, dumbbells[i][0], dumbbells[i][1], dumbbells[i][2]);
        if (verify_graph(&g, 0) != 0) rc = 1;
    }

    /* Even-cycle plateau exact boundary check: C_4+P_1 at alpha_1 = 2/3 passes */
    build_lollipop(&g, 4, 1);
    snprintf(g.name, sizeof(g.name), "C_4+P_1[plat]");
    g.c[0] = qf_from_rat(1, 9);
    g.c[1] = qf_from_rat(1, 9);
    g.c[2] = qf_from_rat(2, 9);
    g.c[3] = qf_from_rat(2, 9);
    g.c[4] = qf_from_rat(1, 3);
    if (verify_graph(&g, 0) != 0) rc = 1;

    if (run_selftest() != 0) rc = 1;
    if (rc == 0) {
        printf("ALL C99 EXACT FIELD CERTIFICATES PASSED\n");
    }
    return rc;
}
