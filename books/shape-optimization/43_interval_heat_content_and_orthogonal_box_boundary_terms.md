# 第四十三章　区间与正交盒的热含量怎样把体积、边界和角写进短时展开

相同体积的区域不一定具有相同的热损失：当时间非常短时，只有靠近固定边界的一层明显降温。对于具有平直边界和直角交汇的正交盒，可以不借助一般边界渐近理论，直接从区间的正弦特征基和 Gaussian 求和得到精确展开。乘积结构还会把不同方向的贡献相乘，于是长时间最低频率、短时间表面积乃至不同余维边界的系数，都出现在同一条曲线上。这个例子同时提醒我们，不可把光滑边界的局部公式未经论证推广到任意角点。

## 43.1 区间的热含量和逆矩

取 $I_L=(0,L)$，$L>0$。归一振型与特征值是

$$
 \phi_n(x)=\sqrt{\frac2L}\sin\frac{n\pi x}L,\qquad
 \lambda_n=\frac{n^2\pi^2}{L^2}\quad(n\ge1).
$$

直接积分，

$$
 b_n=\sqrt{\frac2L}\frac{L}{n\pi}(1-(-1)^n).
$$

偶数 $n$ 不可见；奇数 $n$ 有 $a_n=8L/(n^2\pi^2)$。由[前一章](42_dirichlet_heat_content_and_inverse_spectral_moments.md)的公式，

$$
 \boxed{Q_L(t)=\frac{8L}{\pi^2}\sum_{\substack{n\ge1\\n\ \text{odd}}}
 \frac{e^{-n^2\pi^2t/L^2}}{n^2}.}
 \tag{43.1}
$$

对 $p\ge0$，逆矩可写成

$$
 M_p(I_L)=
 \frac{8L^{2p+1}}{\pi^{2p+2}}(1-2^{-2p-2})\zeta(2p+2).
 \tag{43.2}
$$

这里 $\zeta(s)=\sum_{n\ge1}n^{-s}$ 在 $s>1$ 上收敛。式 (43.2) 是把 (43.1) 的奇数和拆为全体正整数减去偶数部分所得，不需要 ζ 函数的解析延拓。

用 $v(x)=x(L-x)/2$ 解一维 Poisson 方程，直接计算验证 $M_1=\int_0^L v=L^3/12$、$M_2=\int_0^L v^2=L^5/120$。特别地，$r_0=L^2/12,\ r_1=L^2/10$，它们低于并收敛方向指向 $1/\lambda_1=L^2/\pi^2$。

## 43.2 短时热损失来自两个端点

**定理 43.1（区间短时展开）。** 当 $t\downarrow0$，

$$
 Q_L(t)=L-\frac4{\sqrt\pi}\sqrt t
 +O_L\left(\sqrt t\,e^{-L^2/(4t)}\right).
 \tag{43.3}
$$

**证明。** 按 (43.1) 对 $t>0$ 求导，得

$$
 Q_L'(t)=-\frac8L\sum_{\substack{n\ge1\\n\ \text{odd}}}e^{-a n^2},
 \qquad a=\pi^2t/L^2.
 \tag{43.4}
$$

用 Gaussian Poisson 求和公式

$$
 \Theta(a)=\sum_{n\in\mathbb Z}e^{-an^2}
 =\sqrt{\frac\pi a}\sum_{k\in\mathbb Z}e^{-\pi^2k^2/a}.
 \tag{43.5}
$$

该公式也可从 Fourier 级数得到：对 $e^{-ax^2}$ 作周期为 $1$ 的平移求和，其第 $k$ 个 Fourier 系数是 $\int_{\mathbb R}e^{-ax^2}e^{-2\pi ikx}dx=\sqrt{\pi/a}\,e^{-\pi^2k^2/a}$；系数绝对可和，在原点取值即 (43.5)。

正奇数和等于 $(\Theta(a)-\Theta(4a))/2$。代入 (43.5)，零频项差给出 $\frac14\sqrt{\pi/a}$。其余项用 $\sum_{k\ge1}e^{-bk^2}\le e^{-b}/(1-e^{-b})$ 控制，于是对于充分小 $a>0$，

$$
 \sum_{\substack{n\ge1\\n\ \text{odd}}}e^{-an^2}
 =\frac14\sqrt{\frac\pi a}
 +O\left(a^{-1/2}e^{-\pi^2/(4a)}\right).
$$

由 (43.4) 得

$$
 Q_L'(t)=-\frac2{\sqrt{\pi t}}
 +O_L\left(t^{-1/2}e^{-L^2/(4t)}\right).
$$

$Q_L(0)=L$ 由 Parseval 或 $L^2$ 强连续性得到。误差在零点可积，且 $\int_0^t s^{-1/2}e^{-c/s}ds\le2\sqrt t e^{-c/t}$。从 $\varepsilon$ 积分到 $t$ 后令 $\varepsilon\downarrow0$，得 (43.3)。证毕。

注意主项与区间长度无关。每个端点都贡献 $2\sqrt{t/\pi}$ 的热量损失；长度影响两个端点彼此感应时所产生的指数小改正。这是零边界初温并不相容时的一个可计算结果。

## 43.3 乘积区域的精确因子化

设 $B=\prod_{i=1}^d(0,L_i)$ 为 $d$ 维正交盒。记 $L_{\min}=\min_i L_i>0$。

**命题 43.2（热含量的乘法）。** 对 $t\ge0$，有

$$
 Q_B(t)=\prod_{i=1}^d Q_{L_i}(t).
 \tag{43.6}
$$

**证明。** 各区间的正弦基的张量积是 $L^2(B)$ 的标准正交基（由反复 Fubini 和基的完备性得出）。振型
$\phi_{\boldsymbol n}(x)=\prod_i\phi_{n_i}(x_i)$ 属于 Dirichlet 算子定义域，特征值 $\lambda_{\boldsymbol n}=\sum_i\lambda_{n_i}$。因积分可分解，其谱权为 $\prod_i a_{n_i}$。在 (42.1) 中对非负和反复用 Tonelli，将多重级数拆为各因子，即 (43.6)。证毕。

这里只是热含量按时间点相乘，逆矩一般不相乘。例如矩形的 $T$ 是

$$
 T(I_a\times I_b)=\int_0^\infty Q_a(t)Q_b(t)\,dt
 =\sum_{\substack{m,n\ge1\\m,n\ \text{odd}}}
 \frac{64ab}{\pi^6 m^2n^2(m^2/a^2+n^2/b^2)}.
 \tag{43.7}
$$

分母中是特征值的和，而不是特征值的乘积。式 (43.7) 的积分交换由正项保证；它与第二十四章的矩形扭转刚度单和式刻画同一个 Dirichlet 弱解积分。

## 43.4 边界余维系数与长时间指数

记 $V=\prod_i L_i$，以及第 $k$ 个初等对称多项式 $e_k(L_1^{-1},\ldots,L_d^{-1})=\sum_{1\le i_1<\cdots<i_k\le d}(L_{i_1}\cdots L_{i_k})^{-1}$，$e_0=1$。

**定理 43.3（正交盒的完整代数短时项）。** 对固定的盒子 $B$，当 $t\downarrow0$ 时，

$$
 Q_B(t)=V\sum_{k=0}^d\left(-\frac4{\sqrt\pi}\right)^k
 e_k(L_1^{-1},\ldots,L_d^{-1})t^{k/2}
 +O_B\left(\sqrt t\,e^{-L_{\min}^2/(4t)}\right).
 \tag{43.8}
$$

**证明。** 将 (43.3) 逐因子代入 (43.6)。所有因子在小 $t$ 时有界，而一个误差因子被 $C_B\sqrt t e^{-L_{\min}^2/(4t)}$ 控制。用乘积差的望远镜公式知完整误差同阶；主乘积 $\prod_i(L_i-4\sqrt{t/\pi})$ 展开得到前项。证毕。

盒子的表面积 $S=2V\sum_i L_i^{-1}$，故 $t^{1/2}$ 的系数为 $-2S/\sqrt\pi$。更一般地，所有余维 $k$ 面的 $(d-k)$ 维体积之和为 $F_k=2^kVe_k$（选定 $k$ 个坐标方向，每个有两种端点选择）。所以 $t^{k/2}$ 系数是 $(-2/\sqrt\pi)^kF_k$。对于矩形，周长 $P=2(a+b)$，得到

$$
 Q_{a,b}(t)=ab-\frac{2P}{\sqrt\pi}\sqrt t+\frac{16}{\pi}t
 +O_{a,b}\left(\sqrt t\,e^{-\min(a,b)^2/(4t)}\right).
 \tag{43.9}
$$

这里 $t$ 项来自四个直角，并非某个尚未证明的一般曲率项。

另一方面，由 (43.1) 的最低奇数模和 (43.6)，

$$
 \lim_{t\to\infty}e^{\pi^2t\sum_i L_i^{-2}}Q_B(t)
 =\left(\frac8{\pi^2}\right)^dV.
 \tag{43.10}
$$

固定矩形面积 $ab=A$ 时，正方形使周长 $P$ 最小，也使长时指数 $\lambda_1=\pi^2(a^{-2}+b^{-2})$ 最小；两结论均由 AM–GM 得出。结合 (43.9)、(43.10)，对于同面积非正方矩形，正方形的热含量在充分短以及充分长的正时间上均严格较大。此结论没有直接证明中间所有时间的比较；若研究整个时间区间的最优形状，还需额外分析。

## 习题

<div data-mb-exercise="ch43-ex01">

长度 $L=2$ 的区间的第一个可见谱权与第二个可见谱权分别是多少？计算 $T,M_2,r_0,r_1$。

</div>

<div data-mb-exercise="ch43-ex02">

计算单位立方体热含量短时展开中全部四项，并指出各项的余维意义。

</div>

<div data-mb-exercise="ch43-ex03">

证明对矩形 $I_a\times I_b$，首 Dirichlet 特征值为 $\pi^2(a^{-2}+b^{-2})$，并求对应的热含量谱权。说明固定面积条件下这两个量如何随长宽比改变。

</div>

<div data-mb-exercise="ch43-ex04">

设两个二维矩形的热含量对每个 $t>0$ 相同。证明二者边长相同（允许交换两边）。

</div>

<div data-mb-exercise="ch43-ex05">

用 (43.7) 的最小谱点和 $\sum a_j=ab$，给出矩形扭转刚度的显式严格双边界。当 $a=b=L$ 时将结果化简为 $L^4$ 的倍数。

</div>

[查看本章题解](SOLUTIONS.md#第四十三章)
