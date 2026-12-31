# Exercise 45.4 — actual cigar area and weighted boundary flux

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter45 lines185–189, answer2315–2319, context45 42–54/90–110/123–137 and context44 77–95/135–157.

完整原题与配答。先行(45.8)的实际雪茄径向度量球与角周期2π体积读数，及(45.10)规范势u₀=0的真实加权密度作为源明确前置；定义普通面积与加权面积为实际区间积分，用实际 f=tanh(aρ)/a、u=−2 log cosh及真实加权密度 e^{-u}f，逐个证明原函数、FTC得准确logcosh及sinh²面积公式。证明真实logcosh指数恒等式、余项趋零；真实普通比值V/((2π/a)L)→1和加权比值Vu/(πexp(2aL)/(4a²))→1，直接证明实际加权体积→∞。同时以已核验R=2K=4a²/cosh²的实际导数及(44.8)真实漂移算子构造加权角向总边界通量2π e^{-u}f R'，严格证明其为−16πa²tanh²(aρ)，极点0，∞趋−16πa²非零。在任意两个正半径的真实截断径向环域，计算实际加权漂移曲率积分为两界通量差，故无穷远不能不加条件套用闭流形无边界积分刚性；不冒称证明一般全局闭流形散度定理。

Exact source SHA256: d76ad14d9009a775646da6e23403bf4430cb017c520c5b781b9854bcf790f371

Exact paired answer SHA256: 043c39c53e11222bf44c18475720dde2983a52dcd6434ad77e23ea91cec2124d
