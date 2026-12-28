/* Exact number of triangle decompositions of K_n minus F, by exhaustive exact cover.
   Input  (stdin):  lines "n m a1 b1 ... am bm", points 0..n-1, F given by m distinct edges.
   Output (stdout): one exact count per line.
   Restrictions, all checked: 1 <= n <= 31, valid distinct edges, every partial sum fits in 64 bits.
   The search branches on all third points of one fixed uncovered pair; a point with exactly two
   remaining neighbours forces its block.  No symmetry reduction and no hashing. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64;
static int n; static uint32_t A[32];
static void die(const char *s){ fprintf(stderr,"error: %s\n",s); exit(2); }
static u64 rec(int left){
  if(left==0) return 1;
  int u=-1,bd=99;
  for(int i=0;i<n;i++){ int d=__builtin_popcount(A[i]); if(d&1) return 0; if(d&&d<bd){ bd=d; u=i; if(d==2) break; } }
  uint32_t r=A[u];
  int bv=-1,best=99;
  while(r){ int v=__builtin_ctz(r); r&=r-1; int c=__builtin_popcount(A[u]&A[v]); if(c<best){ best=c; bv=v; if(!c) return 0; } }
  uint32_t c=A[u]&A[bv],U=(uint32_t)1<<u,V=(uint32_t)1<<bv; u64 t=0;
  while(c){ int w=__builtin_ctz(c); c&=c-1; uint32_t W=(uint32_t)1<<w;
    A[u]^=V|W; A[bv]^=U|W; A[w]^=U|V;
    u64 s=rec(left-3); if(__builtin_add_overflow(t,s,&t)) die("64-bit overflow");
    A[u]^=V|W; A[bv]^=U|W; A[w]^=U|V; }
  return t; }
int main(void){ int m;
  while(scanf("%d %d",&n,&m)==2){
    if(n<1||n>31||m<0) die("need 1<=n<=31 and m>=0");
    for(int i=0;i<n;i++) A[i]=((((uint32_t)1<<n)-1))^((uint32_t)1<<i);
    for(int i=0;i<m;i++){ int a,b; if(scanf("%d %d",&a,&b)!=2) die("bad edge");
      if(a<0||b<0||a>=n||b>=n||a==b||!(A[a]>>b&1)) die("invalid or repeated edge");
      A[a]&=~((uint32_t)1<<b); A[b]&=~((uint32_t)1<<a); }
    int left=n*(n-1)/2-m; printf("%llu\n",left%3?0ULL:rec(left)); fflush(stdout); }
  return 0; }
