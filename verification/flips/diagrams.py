"""Finite stress tests. These cannot prove the asymptotic diagram lemma."""
import sys
assert sys.prefix != sys.base_prefix
from itertools import product, combinations
from collections import defaultdict, Counter
from random import Random
rng = Random(241226)
stats=Counter()

def tr(S):
    return [(a,b,x,y) for x,y,a,b in S]

def corners(S):
    return {(i,j) for x,y,a,b in S for i in (x,y) for j in (a,b)}|{(0,0)}

def parity(S):
    P=set()
    for x,y,a,b in S:
        for c in product((x,y),(a,b)):
            P.symmetric_difference_update([c])
    return P

def labels(S):
    return {x for x,y in corners(S)}

def component(V,E,x):
    v=[x]
    for y in v:
        for a,b in E:
            if a==y and b in V and b not in v: v.append(b)
            if b==y and a in V and a not in v: v.append(a)
    return v

def valid(S,C):
    assert (0,0) in C and corners(S)<=C
    for A,K in [(S,C),(tr(S),{(y,x) for x,y in C})]:
        adj=defaultdict(set)
        edge=defaultdict(list)
        for x,y in K:adj[x].add(y)
        for x,y,a,b in A:
            edge[x].append((a,b))
            edge[y].append((a,b))
        for x,w in adj.items():
            assert len(component(w,edge[x],min(w)))==len(w), (A,x,w,edge[x])
        assert len(component(set(adj),[(x,y) for x,y,a,b in A],0))==len(adj)

def walsh(S,C):
    rows=defaultdict(int)
    for i,j in parity(S):
        if i*j: rows[i] |= 1<<j
    basis={}
    for v in rows.values():
        while v and v.bit_length() in basis:v ^= basis[v.bit_length()]
        if v:basis[v.bit_length()]=v
    return sum(len(set(w))-1 for w in zip(*C))-len(S)-len(basis)

def reduce_graph(S):
    C=corners(S)
    z=walsh(S,C)
    assert z<=0
    while True:
        valid(S,C)
        assert walsh(S,C)==z
        for target,flip in product((2,0),(False,True)):
            A,K=(tr(S),{(y,x) for x,y in C}) if flip else (S,C)
            nbh=defaultdict(list)
            for x,y in parity(A):nbh[x].append(y)
            v=next((x for x,y in sorted(K) if x!=0 and len(nbh[x])==target),None)
            if v is None:continue
            if target:
                stats["degree 2"]+=1
                y,x=sorted(nbh[v])
                B=[(a,b,y if i==x else i,y if j==x else j) for a,b,i,j in A]
                L={(a,y if b==x else b) for a,b in K}
            else:
                stats["isolate"]+=1
                t=next(i for i,(x,y,a,b) in enumerate(A) if x!=y and v in (x,y))
                r=A[t][0]+A[t][1]-v
                B=[(r if x==v else x,r if y==v else y,a,b)
                   for l,(x,y,a,b) in enumerate(A) if t!=l]
                L={(r if x==v else x,y) for x,y in K}
            S,C=(tr(B),{(y,x) for x,y in L}) if flip else (B,L)
            break
        else:
            assert C==corners(S)
            return S

def gain(S,order):
    P=parity(S)
    seen=set()
    g=0
    for x in order:
        neighbors={y for i,y in P if i==x}
        g+=min(2,len(neighbors-seen))
        seen|=neighbors
    return g

def stress(S):
    stats["inputs"]+=1
    S=reduce_graph(S)
    r,c=len(labels(S))-1,len(labels(tr(S)))-1
    if not r+c:return
    stats["nontrivial"]+=1
    assert walsh(S,corners(S))<0
    if r<c:S=tr(S);r,c=c,r
    e=r+c-len(S)
    if e>0:stats["positive exponent"]+=1
    for A in ([S,tr(S)] if r==c else [S]):
        B=A+[(-x,-y,-a,-b) for x,y,a,b in A]
        E=[(x,y) for x,y,a,b in B]
        V=labels(B)
        assert gain(B,component(V,E,0))>=4*e+2*(r-c)+2
        if r>c: return
        h=sum((x==0)+(y==0) for x,y,a,b in A)
        s=sum(x==0 for x,y in corners(A))
        w=sum(x==0 and y!=0 for x,y in parity(A))
        W=labels(A)-{0}
        while W:
            first=component(W,E,min(W))
            W.difference_update(first)
            b=len({i for x,y,a,l in A if 0 in (x,y) and x+y in first for i in (a,l)})
            if 2*(h+1-s)+b+min(2,w)>=5:
                order=first+component(V-set(first),E,0)
                assert len(order)==len(V)
                assert gain(B,order)>=4*e+3
                stats["squared test"]+=1
                return
        L=[(x+y,a,b) for x,y,a,b in A if 0 in (x,y)]
        if h==1 and s==1:
            stats["dummy"]+=1
            return
        if (s==h and not w) or (s==h+1 and w==1 and h>=2):
            for (x,i,j),(y,k,l) in combinations(L,2):
                if 0 not in (i,j,k,l):continue
                if 0 not in (i,j):x,i,j,y,k,l=y,k,l,x,i,j
                a=i+j
                if a not in (k,l):continue
                b=k+l-a
                T=[q for q in A if not (0 in q[:2] and a in q[2:])]
                T.extend([(0,x,0,b),(x,y,a,b)])
                assert len(T)==len(A) and parity(T)==parity(A)
                valid(T,corners(T))
                stats["slide"]+=1
                return
            raise AssertionError("expected slide")
    # The square through the pinned corner must separate both axes.
    k=next(i for i,(x,y,a,b) in enumerate(S) if 0 in (x,y) and 0 in (a,b))
    T=S[:k]+S[k+1:]
    x,y,a,b=S[k]
    u,v=x+y,a+b
    rows=set(component(labels(S),[(x,y) for x,y,a,b in T],0))
    cols=set(component(labels(tr(S)),[(a,b) for x,y,a,b in T],0))
    assert u not in rows and v not in cols
    n=0
    for p,q in product((0,u),(0,v)):
        part=[(x,y,a,b) for x,y,a,b in T if (x in rows)==(p==0) and (a in cols)==(q==0)]
        part=[(x-p,y-p,a-q,b-q) for x,y,a,b in part]
        valid(part,corners(part))
        n+=len(labels(part))+len(labels(tr(part)))-2
    assert n==r+c-2
    stats["bridge split"]+=1

def trees(n,S=[],leaves=[(0,0)]):
    if not n:
        yield S,leaves
        return
    for l,(i,j) in enumerate(leaves):
        yield from trees(n-1,S+[(i,n,j,n)],leaves[:l]+leaves[l+1:]+[(i,n),(n,n),(n,j)])

def partitions(n,t=()):
    if not n:yield t;return
    for a in range(max(t,default=-1)+2):
        yield from partitions(n-1,t+(a,))

def quotient(S,L,p):
    R=list(range(len(S)+1))
    C=R.copy()
    for (i,j),a in zip(L,p):
        x,y=L[p.index(a)]
        for g,l,r in [(R,i,x),(C,j,y)]:
            i0,i1=sorted((g[l],g[r]))
            g[:]=[i0 if a==i1 else a for a in g]
    return [(R[x],R[y],C[a],C[b]) for x,y,a,b in S]

for n in range(1,4):
    for S,L in trees(n):
        for p in partitions(len(L)):stress(quotient(S,L,p))
print('cubic histories and leaf partitions through three squares',dict(sorted(stats.items())))
stats.clear()
for _ in range(1400):
    S=[];L=[(0,0)]
    n=rng.randrange(4,14)
    for a in range(1,n+1):
        i,j=L.pop(rng.randrange(len(L)))
        S.append((i,a,j,a))
        L.extend([(i,a),(a,a),(a,j)])
        if rng.randrange(2):L.extend([(i,j)]*2)
    count=rng.randrange(1,len(L))
    stress(quotient(S,L,[rng.randrange(count) for _ in L]))
print('random nested products and whole-cell identifications',dict(sorted(stats.items())))
stats.clear()
for size in range(4,11):
    base=[(x,y,x,y) for x,y in combinations(range(1,size+1),2)
          if (x==1 and size>4) or y-x in (1,2) or x+size-y in (1,2)]
    for extra in [[(0,1,0,1)],[(0,1,0,1),(0,2,1,2)],[(0,1,0,1),(0,2,0,1)],[(0,1,0,0)],[(0,1,0,1),(0,2,0,2)]]:
        if extra==[(0,1,0,0)]:
            stress([(x,y,0 if a==1 else a,0 if b==1 else b) for x,y,a,b in base]+extra)
        else:stress(base+extra)
for size in range(3,15):
    edges=[(x*size+i+1,x*size+(i+1)%size+1) for x in range(2) for i in range(size)]
    edges+=[(i+1,i+1+size) for i in range(size)]
    x,y=edges.pop()
    w=2*size+1
    stress([(a,b,a,b) for a,b in edges+[(x,w),(y,w),(0,w)]])
    stress([(a,b,a,b) for a,b in edges+[(x,0),(y,0)]])
print('designed linked squares, cycles and cubic graphs',dict(sorted(stats.items())))
