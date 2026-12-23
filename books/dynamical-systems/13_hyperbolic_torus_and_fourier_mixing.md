# 第十三章　环面没有扩张，为什么 Fourier 波仍会被推远

把一张方形纸的对边粘起来，点被线性拉长以后还可以绕回原来的区域。整体面积没有变，局部却沿一个方向拉长、沿另一个方向压短，因而几个时刻前的粗略位置越来越难从现在的粗略位置读回。用点轨道看，这种混合不容易一次证明；对一列正弦波，情况反而简单：每次迭代把其频率换成另一个整数向量。只要任何非零频率终究被推到任意高处，跟固定低频的相关就会消失。本章将这一说法做成混合证明，并算出光滑观测量的衰减速度。

## 13.1 变的是频率，不是波的振幅

令 $\mathbb T^2=\mathbb R^2/\mathbb Z^2$，取归一化面积测度 $\mu$。设 $A$ 是 $2$ 阶整数矩阵，$\det A=\pm1$，且无特征值在单位圆上。于是 $A$ 可逆且 $A^{-1}$ 也是整数矩阵，映射
$$
T(x)=Ax\pmod{\mathbb Z^2}
$$
是环面自同构。这样的矩阵在二维有两个不同的实特征值 $\lambda_u,\lambda_s$，可编号使 $\Lambda=|\lambda_u|>1$、$|\lambda_s|=\Lambda^{-1}$；否则共轭复根或重实根的模都只能是 $1$。设 $B=A^\mathsf T$。对 $k\in\mathbb Z^2$，记 Fourier 字符 $e_k(x)=e^{2\pi i k\cdot x}$。

**命题 13.1（Fourier 频率推进与面积不变）。** 每个 $k$ 都满足 $e_k\circ T=e_{Bk}$，且 $T$ 保持 $\mu$。对每个 $k\ne0$，$|B^n k|\to\infty$。

**证明。** 第一式由点积换顺序直接得到。$B$ 是整数格上的双射，故当 $k=0$ 时 $e_k\circ T$ 的积分为 $1$，当 $k\ne0$ 时积分为零。三角多项式在连续函数中一致稠密，故由这些积分恒等式可确定 $T_*\mu=\mu$。对最后的断言，若非零整数向量位于 $B$ 的稳定特征直线，则 $B^n k$ 是始终非零的整数向量，却趋于零，矛盾。因此它有非零不稳定分量，范数必趋于无穷。

## 13.2 混合是固定观测窗的相关消失

用 $(f,g)=\int f\,\overline g\,d\mu$，记 Fourier 系数为 $\widehat f(k)=(f,e_k)$。定义相关的中心化形式
$$
\mathcal C_n(f,g)=(f\circ T^n,g)-\widehat f(0)\,\overline{\widehat g(0)} .
$$

**定理 13.2（双曲环面自同构的混合）。** 对所有 $f,g\in L^2(\mu)$，$\mathcal C_n(f,g)\to0$。特别地，代入集合指示函数便得到[第九章](09_measure_mixing_and_correlations.md)定义的测度混合。

**证明。** $T$ 保测，所以 $f\mapsto f\circ T$ 保持 $L^2$ 范数。按命题 13.1 和 Parseval，
$$
\mathcal C_n(f,g)=\sum_{k\ne0}\widehat f(k)\,
\overline{\widehat g(B^n k)} .
$$
若 $f,g$ 是三角多项式，这个和式从某个 $n$ 起严格为零：只有有限多个非零 $k$ 需要追踪，且 $B^n k$ 终将离开 $g$ 的有限频率支撑。对一般的 $L^2$ 观测，用三角多项式逼近去均值后的 $f,g$，Cauchy–Schwarz 与保范数性把相关误差统一控制在逼近误差内。先取迭代次数极限，再令逼近误差趋零即得结论。这不是说单个点的未来不可逆；$T$ 本身完全可逆。

## 13.3 两次观测若都足够平滑，就有定量速度

对 $s>0$ 记
$$
|f|_{\dot H^s}=\left(\sum_{k\ne0}|k|^{2s}|\widehat f(k)|^2\right)^{1/2}.
$$

**定理 13.3（定量相关界）。** 对每个 $s>0$，存在仅依赖 $A,s$ 的 $C_{A,s}$，使对所有上述半范数有限的 $f,g$，
$$
|\mathcal C_n(f,g)|
\le C_{A,s}\Lambda^{-sn}|f|_{\dot H^s}|g|_{\dot H^s}.
$$

**证明。** 对 $B$ 取单位特征向量 $v_u,v_s$，写任一非零整频率 $k=\alpha v_u+\beta v_s$。两个特征直线都没有非零整数向量：稳定线已在命题 13.1 处理，不稳定线对 $B^{-1}$ 是稳定线，而 $B^{-1}$ 同样整矩阵。因此 $\det(k,Bk)$ 是非零整数，其绝对值至少为一。展开得
$$
\det(k,Bk)=\alpha\beta(\lambda_s-\lambda_u)\det(v_u,v_s),
$$
所以 $|\alpha\beta|\ge c_A>0$。特征基的坐标投影有界，从 $k$ 的稳定坐标与 $B^n k$ 的不稳定坐标得
$$
|k|\,|B^n k|\ge c_A'\Lambda^n|\alpha\beta|\ge c_A''\Lambda^n .
$$
把这条下界插入 Fourier 相关公式的每一项；取出系数 $C_{A,s}\Lambda^{-sn}$ 后，剩下
$$
\sum_{k\ne0}|k|^s|\widehat f(k)|\,|B^n k|^s|\widehat g(B^n k)|.
$$
用 Cauchy–Schwarz，且 $B^n$ 在非零整数频率间为双射，得到半范数乘积。这里的指数不是单个频率最小推远的速度，而来自输入与输出频率的乘积下界。

## 习题

<div data-mb-exercise="ch13-ex01">

**习题 13.1。** 令 $A=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)$。求 $\Lambda$，并直接算出整数频率 $k=(p,q)$ 的 $\det(k,A^\mathsf T k)$。说明其值为何不会在非零整频率上等于零。

</div>

<div data-mb-exercise="ch13-ex02">

**习题 13.2。** 取两个非零频率 $k,\ell$。求 $\mathcal C_n(e_k,e_\ell)$ 的确切值。证明至多有一个非负时间能产生非零相关。

</div>

<div data-mb-exercise="ch13-ex03">

**习题 13.3。** 取 $A=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$。它仍保持面积，但不满足双曲假设。找一个不变的零均值函数，直接反证混合。

</div>

<div data-mb-exercise="ch13-ex04">

**习题 13.4。** 固定 $s>0$。允许 $g$ 随 $n$ 改变，构造一组半范数均为 $1$ 的观测，证明定理 13.3 中 $\Lambda^{-sn}$ 不能在统一界中换成更快的指数阶。

</div>

<div data-mb-exercise="ch13-ex05">

**习题 13.5。** 若非零 $f\in L^2(\mu)$ 满足 $f\circ T=\zeta f$，证明 $f$ 必为几乎处处常数，且 $\zeta=1$。明确使用了哪一条混合结论。

</div>
