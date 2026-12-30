# #h-4e9ba1a3f498b9ad Legendre 连分数逼近判据

引理 #h-1eeaa7a5033d4aef。既约有理数\(r=p/q\)，正分母\(q\)就是Mathlib的\(r.den\)，若\(|x-r|<1/(2q^2)\)，则存在\(n\)，其真实连分数渐近期恰为\(r\)。固定Mathlib定理 Real.exists_convs_eq_rat 精确给出以上等式，甚至无须无理数前提，不重复实现。
