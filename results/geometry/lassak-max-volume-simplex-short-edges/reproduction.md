
# Supplementary reproducibility details

The following material was moved unchanged from the scientific proof; it preserves the computational checks.

Exact independent symbolic enumeration certificate, Python/SymPy, optional verification of the short table. It needs no optimization or floating-point arithmetic:

    import sympy as s
    from itertools import combinations
    a,h=s.symbols("a h", real=True)
    b=s.Rational(1,2)-a
    c=s.Matrix([a,a,b,b])
    E=[s.eye(4)[:,i] for i in range(4)]
    d=E[0]-E[1]
    V=E+[2*c-e for e in E]+[c+h*d,c-h*d]
    T=[0,1,2*a,2*a-1,4*a-1,a+h,a-h,a*(2*h+1),
       a*(2*h-1),h*(2*a-1),(2*a-1)/2,
       (2*a-1)*(2*h+1)/2,(2*a-1)*(2*h-1)/2,
       4*a*h,-4*a*h+a+h,4*a*h+a-h]
    table={s.expand(t) for t in T}|{s.expand(-t) for t in T}
    count=0
    for I in combinations(range(10),4):
        # determinant by Leibniz expansion, or exact symbolic det:
        p=s.expand(s.Matrix.hstack(*[V[i] for i in I]).det())
        assert p in table, (I,p)
        count+=1
    assert count==210


