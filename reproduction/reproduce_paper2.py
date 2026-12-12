"""Exact checks using Python 3.10+ and absolute particle coordinates."""
from collections import Counter
from hashlib import sha256
from itertools import product, permutations
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run without -O")
W = [''.join(a) for a in permutations('ABC')]
O = W + [a[::-1].lower() for a in W]
edges = {a: (i, (i+1)%3, a.islower()) for i, s in enumerate(('Aa','Bb','Cc')) for a in s}
short = O + [a+b for a in O for b in O]
targets = [(20,24,18),(50,13,60)]
common = ['acbacbABC','ACBcabcabABC','CABCABBCAABC']


def path(p,k,z,w):
    x,y,u,v = z
    q, P = [0,x,y], [u,v,-u-v]
    for a in w:
        i,j,inv = edges[a]
        if inv:
            q[i] -= P[i]
            q[j] -= P[j]
        d = (-k if inv else k)*(q[j]-q[i])
        P[i],P[j] = (P[i]+d)%p,(P[j]-d)%p
        if not inv:
            q[i] += P[i]
            q[j] += P[j]
        q[i] %= p
        q[j] %= p
        yield (q[1]-q[0])%p,(q[2]-q[1])%p,(q[0]-q[2])%p


def ask(p,k,z,w):
    for t,(a,b,c) in enumerate(path(p,k,(1,*z),w),1):
        if not (a and b and c):
            return t,(a==0)+2*(b==0)+4*(c==0)
    return 0,0


def chart(p):
    return product(range(2,p),range(p),range(p))


def rows(p,w):
    cols = [path(p,1,[int(i==j) for i in range(4)],w) for j in range(4)]
    return [list(zip(*c)) for c in zip(*cols)]


def basis(p,rr):
    b = {}
    for r in rr:
        for i in range(4):
            if r[i]%p:
                if i not in b:
                    b[i] = tuple(x*pow(r[i],-1,p)%p for x in r)
                    break
                r = [(x-r[i]*y)%p for x,y in zip(r,b[i])]
    return b


def sheet():
    p = 61
    mats = [rows(p,w) for w in short]
    dist = Counter()
    for y,u in product(range(2,p),range(p)):
        z = y,u,(1-y-u)%p
        if ask(p,1,z,'CBA')[0]:
            continue
        hits,rr = 0,[]
        for w,M in zip(short,mats):
            t,m = ask(p,1,z,w)
            if t:
                hits += 1
                rr.extend(r for i,r in enumerate(M[t-1]) if m & (1<<i))
        b = basis(p,rr)
        dist[len(b)] += 1
        if z in targets or z == (3,1,58):
            print('sheet',z,'hits',hits,'basis',b)
            if z in targets:
                assert hits == 64 and b == {0:(1,60,60,60)}
            else:
                assert len(b) == 3
    assert dist == {1:1513,2:1486,3:249}
    print('guarded CBA',sum(dist.values()),dict(sorted(dist.items())))


def filter_resets(z,qs,hidden=False):
    left = ((k,t) for k in (range(61) if hidden else [1]) for t in chart(61))
    out = []
    for w in qs:
        r = ask(61,1,z,w)
        left = [(k,t) for k,t in left if ask(61,k,t,w)==r]
        out.append((r,len(left)))
    print('hidden' if hidden else 'fixed',z,qs,out)
    assert left == [(1,z)]
    return out


def families(p,y):
    h = pow(3,-1,p)
    return [(y,u%p,v%p) for u,v in
            ((1-y,y),(y-1,-y),(-(y+1)*h,(2-y)*h),(-1,1-y),(-y,1))]


def algebra(p,k):
    out = set()
    for y in range(2,p):
        _,_,h,a,b = families(p,y)
        if k == 1:
            out.add(h)
        elif (y*y-y+1)%p == 0:
            if (3*(k-1)**2+4)%p == 0:
                out.add(h)
            for t,z in [(y,a),(1-y,b)]:
                if ((t-3+2*k)*(t-k+1)*(2*t-2+k))%p == 0:
                    out.add(z)
    return out


def sweep(p):
    R = sorted(set(range(2,p))-{p-1,2,(p+1)//2})
    lines = [set(L) for L in zip(*(families(p,y) for y in R))]
    print('p',p,'R',len(R))
    counts = []
    for k in range(p):
        found = {}
        # Exhaust the entire chart. Abort a test at its first surviving opening.
        for z in chart(p):
            m = []
            for d in 'ABCabc':
                r = ask(p,k,z,d)[1]
                if not r:
                    break
                m.append(r)
            else:
                found[z] = tuple(m)
        assert set(found) == algebra(p,k)
        if k != 1:
            assert len(set(found.values())) == len(found)
            if p%3 == 2:
                assert not found
        if k == 2:
            assert set(found) == ({(3,1,2),(5,5,6)} if p==7 else set())
        if (p,k) in [(7,2),(13,5)]:
            print('B',k,found)
            if p == 13:
                assert len(found)==4 and (4,7,8) in found
        counts.append(len(found))
    print('all k B counts',counts)

    def A(z):
        return tuple(ask(p,1,z,w) for w in W), ''.join(
            str(int(ask(p,1,z,w)[0]==0)) for w in O[6:])

    def B(z):
        return tuple(ask(p,1,z,w) for w in O)

    # Equality on these signatures implies equality on arbitrary suffixes:
    # every relevant first word terminates.
    for obs,indices in ((A,[0,1,2]),(B,[2,3,4])):
        groups = {}
        for i in indices:
            sig = obs(next(iter(lines[i])))
            if obs == A:
                assert sig[1] == ('100110','011001','000000')[i]
                assert sig[0] == tuple((1,m) for m in
                    ((2,2,4,4,1,1),(4,4,1,1,2,2),(1,1,2,2,4,4))[i])
            else:
                assert all(t for t,m in sig)
            groups[sig] = (i,set())
        assert len(groups)==3
        for z in chart(p):
            if ask(p,1,z,'A')[0] or (obs==B and ask(p,1,z,'a')[0]):
                sig = obs(z)
                if sig in groups:
                    groups[sig][1].add(z)
        assert all(L==lines[i] for i,L in groups.values())
        print('Stage',obs.__name__,[len(L) for i,L in groups.values()])

    for i,w,q in [(0,'cba','cbaACB'),(1,'bca','bcaABC')]:
        sig = Counter(tuple(ask(p,1,z,s) for s in short[12:]) for z in lines[i])
        big = max(sig.values())
        assert big == max(1,p-23)
        long = {ask(p,1,z,w*(p-1)) for z in lines[i]}
        assert len(long)==p-5 and (0,0) not in long
        for z in lines[i]:
            assert ask(p,1,z,q) == ((6,1) if (2*z[0]+1-4*i)%p==0 else (0,0))
        print(w,'two-word maximum',big,'long unique hits',len(long))
    if p>=13:
        inv = lambda d: pow(d,-1,p)
        E = {a*inv(b)%p for a,b in [(4,5),(1,5),(5,4),(5,1),(-4,1),(-1,4)]}
        assert len(E)==6 and E<=set(R)
        joint = [(k,(y,u%p,v%p)) for y in R for k,u,v in
                 [(inv(2),0,0),(3*inv(2)%p,-2*(1+y)*inv(3),2*(2-y)*inv(3))]
                 if not (k!=inv(2) and y in E)]
        assert len(joint)==2*p-16
        assert {tuple(ask(p,k,z,w) for w in O) for k,z in joint} == {
            tuple((1,m) for m in [1,1,2,2,4,4])+tuple((3,m) for m in [4,2,4,1,2,1])}
        print('mixed family',len(joint))


def census():
    raw = Path(__file__).with_name('e1.json').read_bytes()
    digest = sha256(raw).hexdigest()
    assert digest == '364045e359158c63a323919f192ae35c9301d7676284a077806f78da68f0978e'
    print('E1 normalized records (digest and totals only)',digest)
    data = json.loads(raw)
    assert [r['n'] for r in data]==[17,31,43,61]
    assert sum(r['states'] for r in data)==17589300
    for r in data:
        p = r['n']
        assert r['states']==p**3*(p-2) and r['inverseErrors']==0
        assert r['rounds'][-2:]==[r['classes']]*2
        assert r['rounds'][1]*100000 >= 96886*r['classes']
        d = r['perK'][1]
        assert d['k']==1 and d['cross_law']==d['ambiguous_viable']==0
        assert d['joint_ambiguous']==3*(p-5)
        print(p,r['states'],r['rounds'][1],r['classes'],d['joint_ambiguous'])


def hidden_check():
    # The first query is shared, with different replies. Stream the whole universe once.
    replies = [ask(61,1,z,common[0]) for z in targets]
    left = [[],[]]
    for k in range(61):
        for t in chart(61):
            a = ask(61,k,t,common[0])
            if a in replies:
                left[replies.index(a)].append((k,t))
    for z,L,end,expected in zip(targets,left,['ABC','cba'],
                                 [[160301,1656,17,1],[152776,1612,13,1]]):
        sizes = [len(L)]
        for w in common[1:]+[end]:
            a = ask(61,1,z,w)
            L = [(k,t) for k,t in L if ask(61,k,t,w)==a]
            sizes.append(len(L))
        print('hidden',z,end,a,sizes)
        assert sizes==expected and L==[(1,z)]


if __name__ == '__main__':
    census()
    sheet()
    assert filter_resets(targets[0],common)==[((7,2),2872),((10,1),44),((11,2),1)]
    assert filter_resets(targets[1],common)==[((8,2),2923),((10,2),43),((10,4),1)]
    assert filter_resets(targets[0],['bacBCAABC',common[0]])==[((8,7),53),((7,2),1)]
    filter_resets(targets[0],['ACBABCCBA','ACBABCABCCAB','ACBBACCABCAB'])
    filter_resets(targets[1],['ACBABCCBA','ACBACBACBBAC','CABCABBCAABC'])
    for prime in (7,13,17,31,43,61):
        sweep(prime)
    hidden_check()
    print('PASS')

