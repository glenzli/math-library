# Approximation theory — Ch.77 exact high-dimensional weighted layer asymptotic

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Complete lines 65–73 only.

- 65–73 theorem h-bc9bc5cff206ea51: 真实d≥2互素正整数权重层计数b_{w,q}具准确首项A·binom(q+d−1,d−1)，真实余项O((1+q)^{d−2})，实际渐近K_w q^{d−1}，首项系数K_w=2^{−d}/((d−1)!∏w_i)。 对已验真实计数正式幂级数及其分子分母多项式提升至复数；实际分母按所有坐标简单单位根因子计根重数，互素排除非1同阶根。几何和精确分解D=(1−X)^d D_geom，实际N−A D_geom在1为零故整除1−X；定义实际剩余正式幂级数E=B−A(1−X)^{−d}并严格推出D_residual E=F，D_residual所有根为单位根且重数≤d−1。由复多项式真实分裂根因子及Mathlib真实部分分式定理在PowerSeries复代数中给出E的有限分式及多项式部分；余式次数<1故为常数。每线性逆分母的k次幂系数精确为常数乘ζ^{−q} binom(q+k−1,k−1)，ζ模1使模恰为binom，有限求和和实际多项式最终无系数给出真实余项界。真实二项式渐近和little-o幂比较证明实际归一极限及渐近等价。仅L65–73；L75已独立验收。
