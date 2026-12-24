"""Exact rational upper enclosures for one four-pair initial descent."""
import sys
from fractions import Fraction as F
assert sys.prefix != sys.base_prefix
theta, gamma = F(799,1000), F(1,1000)

def report(k):
    a = k + (k % 2)
    return theta**a * (1-gamma+gamma/(a+1))

def solve(matrix, target):
    """Solve a positive Gram system by ordinary exact elimination."""
    a = [r+[t] for r,t in zip(matrix,target)]
    for i,row in enumerate(a):
        assert row[i]>0
        a[i]=[x/row[i] for x in row]
        for j in range(len(a)):
            if i!=j and a[j][i]:
                a[j]=[x-a[j][i]*y for x,y in zip(a[j],a[i])]
    return [r[-1] for r in a]

def transfer(gram, mean, linear):
    """Minimize norm squared with mean 1 and zero linear component."""
    a, b = solve(gram,mean),solve(gram,linear)
    def dot(u,v):return sum(x*y for x,y in zip(u,v))
    aa, ab, bb = dot(mean,a),dot(linear,a),dot(linear,b)
    assert ab==dot(mean,b) and aa*bb>ab**2
    return bb/(aa*bb-ab**2)-1

def spectral(v, degree):
    m=[F(1)]
    for k in range(1,2*degree+1):
        m.append(m[-1]+v*sum(m[j-2]*m[k-j] for j in range(2,k+1,2)))
    I=range(1,degree+1,2)
    return transfer([[m[i+j] for j in I] for i in I],
                    [m[i] for i in I],[m[i+1]-m[i] for i in I])

def scalar(s, degree):
    g=[F(1),F(1)]
    for k in range(2,2*degree+1):
        g.append(g[k-1]+s*(k-1)*g[k-2])
    I=[(i,k-i) for k in range(1,degree+1,2) for i in range(k+1)]
    return transfer([[g[i+a]*report(j+b) for a,b in I] for i,j in I],
                    [g[i]*report(j) for i,j in I],
                    [(g[i+1]-g[i])*report(j) for i,j in I])

def up(v):
    assert v>0
    return F(-(-v.numerator * 10**6 // v.denominator),10**6)

def path(d,k):
    q=report(1)
    assert q==report(2)
    v=up(1/q-1)
    print('q =',q,'initial v <=',v)
    for i in range(4):
        s=up(spectral(v,d))
        v=up(scalar(s,k))
        print(i+1, 's <=',int(s*10**6),'v <=',int(v*10**6),'(millionths)')
    return v
if __name__ == '__main__':
    assert path(13,9)<F(1,1000)
