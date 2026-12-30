# Exercise 41.4 — genuine associate-family matrix and shape invariant

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter41 lines172–176, answer2175–2179, context140–148.

完整原题和配答：实际实数二阶矩阵；逐项真实矩阵乘积JS、实际矩阵线性组合Sθ，求得a′=a cosθ−b sinθ、b′=b cosθ+a sinθ及Sθ的精确对称无迹矩阵。根源为真实三角恒等式，严格证明平面旋转平方和保持，由真实二阶矩阵迹、行列式直接推得det Sθ=−(a²+b²)=det S及对称性；附证源相关rotationFactor矩阵和det=1、实际矩阵乘法分解。进一步不止独立数组计算：选真实二维曲线商切空间的实际任意正交基，利用Mathlib真矩阵—线性算子等价构造实际S,J,Sθ，严格验证实际复合和作用的矩阵。通过真实度量双线性映射与正交基扩张，证明实际Sθ是自伴，利用真实基无关线性迹和行列式得到对应不变量。原局部点态练习完整，不假称一般伴随族全局存在性或∇J的非本题证明。

Exact source SHA256: 9c361c179a3597b707b2ce086181143a4e9cfb6aff4a2d702d2a31f697d6c903

Exact paired answer SHA256: bcf1dd2a38b38a0127f11f370b44404807527d6f0565e666f78a7f7bfd7ae905
