# Exercise 43.4 — true cone volume and unique harmonic radial boundary problem

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter43 lines136–140, answer2239–2249, context chapter43 84–114.

完整原题及配答。以原(43.4)明确的切片真实体积测度乘径向 Lebesgue 密度为前提，定义截段的实际迭代积分 ∫[a,b]∫N r^m dV_h dr，真实求值 |N|_h (b^(m+1)-a^(m+1))/(m+1)，保留紧切片具有限体积的原几何关系。对原(43.5)径向算子明确使用原先推导等价的 r^(-m)(r^m u')'，实际定义为自然幂、真实导数及其逆；证明 m≥2、0<a<b 时 r^(1-m) 严格下降故分母非零；实际积分 r^(-m) 的原函数，一阶导、边界值、常通量及其真导数为零。任意包含两边界点的真实连通正半径开域中，对源光滑径向函数（其实只需 u、u' 可微）由通量导数零推出常流量，再求真实原函数得 A+B r^(1-m)，边界确定唯一所写解，不假定此幂形式。未独立声称一般多图(43.4)/(43.5)已编码为全局Riemannian measure/operator定理，只应用原题之前明确的体积密度与径向散度表达。

Exact source SHA256: 0ea3f488e56a7fd796bbbad2a46372e70cedbe608c8c1eed03e323cc365f508f

Exact paired answer SHA256: 90c603398adf7466a354ecb1fe2afd313fddbbcc6a69e36db15b7966d84e4867
