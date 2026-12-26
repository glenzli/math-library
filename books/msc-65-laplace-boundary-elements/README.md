# Laplace 方程的圆弧边界元

给定一只圆盘边缘的温度，圆盘内达到稳态时的温度满足 Laplace 方程。可以在整个圆盘上离散求解，也可以先在边缘计算一组分布强度，再用积分求任一点的温度。本书从单位圆的对数单层势开始，把未知量放到相邻的圆弧上，并用离散方程估计圆盘内部的误差。

阅读需要基础复数、微积分、线性方程组和 Fourier 级数。书中使用归一化的角度测度，自行导出单层势的 Fourier 乘子、常数核空间、圆弧自作用积分和能量误差。所给收敛估计适用于圆盘内固定的较小闭圆盘。

1. [圆盘内的温度怎样由边缘上的分布给出](01_circular_logarithmic_single_layer.md)
2. [用圆弧常数求边界密度和内部误差](02_panel_galerkin_and_interior_error.md)

[习题解答](SOLUTIONS.md)

3. [圆弧加密以后哪些误差会被放大](03_circulant_spectrum_and_conditioning.md)
