# Exercise 36.4 — spherical tube two-radius readout

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter36 lines138–142, answer1975–1985, context5–19,84–94. Actual Jacobi trigonometric coefficients, definite integral, strict quotient monotonicity and Cramer reconstruction from source (36.5).

完整原题及配答：真实使用s_c在c=1的sqrt公式及普通导数所定义k_c，以实际正弦和余弦得a=2sin x cos x，b=4π∫_0^x s_c(t)^2dt经固定Mathlib真实区间积分得2π(x−sin x cos x)；实际函数sin y−y cos y从0出发以真实导数y sin y在(0,π)严格递增，故正；实际y/sin y商导数为该正量除以sin²y，由真实中值定理严格递增。利用真实二倍角和a>0得b/a=π((2x)/sin(2x)−1)严格递增，从而系数行列式严格正。真实线性方程组Cramer反演两个量，任意实数面积和Euler参数唯一，所以整数Euler值同样唯一；另给真实面积测度总质量和整数Euler参数、任意实际体积读数函数V在两半径满足原给定(36.5)的实例，完整保留两半径须在真实正常管单射区间的来源条件，未假称一般(36.5)几何等式本身已经形式化。

Exact source SHA256: a4a0bc4e7a1900d183531fa7ba24460a34fd6560e4befceddf47d94e4b9cf79b

Exact paired answer SHA256: 6effe81a383a0926cad640aee0609f24d725256a9ea9d1ba124d8bf726fb8acb
