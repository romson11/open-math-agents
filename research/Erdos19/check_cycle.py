from itertools import combinations, combinations_with_replacement

def solution(a,b,c,r):
    # Make c even if possible, otherwise prefer the largest odd block.
    a,b,c=sorted((a,b,c),key=lambda e:(e%2==0,e))
    n=a+b+c-3+r
    p=a-1
    d=a+b-2
    A=frozenset(range(p+1)); B=frozenset(range(p,d+1))
    ca=p; cb=p+d; cc=d
    J=list(range(d+1,n))
    t=c-2
    mates=list(zip(J,reversed(J)))[:len(J)//2]
    correction=None
    if t%2==0 or len(J)%2:
        additions=[x for pair in mates[:t//2] for x in pair]
        if t%2: additions.append(J[len(J)//2])
    elif t>=3:
        v,q=mates[-1]
        pairs=[mates[-2], *mates[:-2]]
        additions=[v,*[x for pair in pairs[:t//2] for x in pair]]
        correction=(v,q)
    else:
        assert a==b==c==3 and n%2==1
        A=frozenset((0,1,2)); B=frozenset((2,4,6)); d=6
        ca=2; cb=8; cc=6; additions=[3]
    C=frozenset([0,d,*additions])
    assert [len(A),len(B),len(C)]==[a,b,c]
    E={A:ca%n,B:cb%n,C:cc%n}
    for x,y in combinations(range(n),2):
        e=frozenset((x,y))
        if not any(e<=block for block in (A,B,C)):
            E[e]=(x+y)%n
    if correction:
        v,q=correction
        assert (2*q-v)%n in C and q not in A|B|C
        E[frozenset((v,q))]=2*q%n
    seen=set()
    for e,col in E.items():
        for x in e:
            assert (x,col) not in seen, (n,a,b,c,r,x,col,e)
            seen.add((x,col))
    return E

if __name__=='__main__':
    count=0
    for a,b,c in combinations_with_replacement(range(3,25),3):
        for r in range(29-a-b-c):
            solution(a,b,c,r);count+=1
    print('verified through n=25:',count)
