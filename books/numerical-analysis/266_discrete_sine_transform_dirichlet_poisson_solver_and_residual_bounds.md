# 第二百六十六章 离散正弦变换与 Dirichlet Poisson 方程的快速求解

周期卷积可以由 DFT 精确对角化，但具有固定边界值的离散微分方程通常不是循环矩阵。对齐次 Dirichlet 边界的一维和矩形二维 Poisson 问题，适当的正弦基可以精确对角化离散差分算子，进而把原大系统求解转成若干快速变换和逐频率除法。本章建立这条求解路线，并分开讨论离散解误差与连续模型离散误差。

## 266.1 一维 Dirichlet 差分矩阵的正弦特征向量

设区间 $[0,L]$，其中 $L>0$，用 $n$ 个内部网格点，步长 $h=L/(n+1)$。考虑齐次边界的离散算子

$$
(A_h u)_j=\frac{2u_j-u_{j-1}-u_{j+1}}{h^2},
\qquad 1\le j\le n,\quad u_0=u_{n+1}=0 .
$$

这是对 $-u''$ 的常用二阶中心差分。令 $\theta_p=p\pi/(n+1)$（$1\le p\le n$），考虑向量 $v^{(p)}_j=\sin(j\theta_p)$。由于两端正弦值为0，且

$$
\sin((j-1)\theta_p)+\sin((j+1)\theta_p)
=2\cos(\theta_p)\sin(j\theta_p),
$$

有

$$
A_h v^{(p)}=\lambda_p v^{(p)},\qquad
\lambda_p=\frac{2-2\cos\theta_p}{h^2}
=\frac4{h^2}\sin^2(\theta_p/2).
$$

这 $n$ 个特征值均正且互异，因为 $\theta_p$ 严格增大并属于 $(0,\pi)$。$A_h$ 为实对称矩阵，所以不同特征向量相互正交。由 $\sin^2 t=(1-\cos 2t)/2$，以及对非平凡的 $(n+1)$ 次单位根取有限和，得到 $\sum_{j=1}^n\cos(2j\theta_p)=-1$。故 $\|v^{(p)}\|_2^2=(n+1)/2$。归一化矩阵

$$
S_{jp}=\sqrt{\frac2{n+1}}\sin\left(\frac{\pi jp}{n+1}\right)
$$

满足 $S^TS=I$，并且 $S^TA_h S=\operatorname{diag}(\lambda_p)$。这就是本章使用的一型离散正弦变换（DST-I）的正交规范。

## 266.2 通过奇延拓和 FFT 实现正弦变换

对 $x=(x_1,\ldots,x_n)^T$，构造长为 $M=2(n+1)$ 的数组 $y$，指标从0到 $M-1$。令 $y_0=y_{n+1}=0$，并令

$$
y_j=x_j,\quad y_{M-j}=-x_j,\qquad 1\le j\le n .
$$

这是相对原端点的奇对称延拓。对于频率 $1\le p\le n$，非归一化 DFT 结果为

$$
\begin{aligned}
(D_M y)_p
&=\sum_{j=1}^n x_j
\left(\exp(-2\pi\mathrm i jp/M)-\exp(2\pi\mathrm i jp/M)\right)\\
&=-2\mathrm i\sum_{j=1}^n x_j
\sin\left(\frac{\pi jp}{n+1}\right).
\end{aligned}
$$

由于 $S$ 的元素关于两个指标对称，$S^T=S$，所以

$$
(S^Tx)_p=\frac{\mathrm i}{\sqrt{2(n+1)}}(D_M y)_p .
$$

对实输入最终结果是实数。延拓长度 $M$ 不一定是二的幂，可以通过上一章的任意长度 FFT 实现，运算量为 $O(n\log n)$。用归一化 DFT 时，还需把这里的 $D_M y$ 换成 $\sqrt M F_M y$，因此 $S^Tx$ 恰好由 $\mathrm i(F_M y)_p$ 给出。正弦变换也可用于逆变换，因为 $S$ 实对称且正交，所以 $S^{-1}=S^T=S$。

对 $A_hu=f$，精确离散求解路线是先求 $\widehat f=S^Tf$，逐项令 $\widehat u_p=\widehat f_p/\lambda_p$，最后 $u=S\widehat u$。这里只有 $n$ 个标量除法和两次快速正弦变换，而没有直接求解稠密矩阵的必要。

## 266.3 二维矩形 Poisson 的逐方向对角化

在矩形 $[0,L_x]\times[0,L_y]$ 上，按两个方向分别取 $n_x,n_y$ 个内部网格点，网格步长分别为 $h_x,h_y$。记两个一维 Dirichlet 差分矩阵为 $A_x,A_y$。设未知量、右端分别按矩阵 $U,F$ 保存，行方向对应 $x$、列方向对应 $y$。五点差分的二维负 Laplace 方程为

$$
A_x U+U A_y=F .
$$

这是因为 $x$ 方向相邻值由左乘处理，而 $y$ 方向相邻值由右乘处理；边界均为0。若边界非零但已给定，可先把边界差分项移至右端，使内部未知量仍应用相同的系数矩阵。

分别定义两个正弦矩阵 $S_x,S_y$ 及特征值 $\lambda_p,\mu_q$。将整个方程左乘 $S_x^T$，右乘 $S_y$，有

$$
\Lambda_x \widehat U+\widehat U\Lambda_y=\widehat F,\qquad
\widehat U=S_x^TUS_y,\quad
\widehat F=S_x^TFS_y .
$$

对每个频率对，

$$
\widehat U_{pq}=\frac{\widehat F_{pq}}{\lambda_p+\mu_q},
\qquad U=S_x\widehat U S_y^T .
$$

所有分母均正，因而给出唯一离散解。实施时可以逐列作 $x$ 方向正弦变换、逐行作 $y$ 方向正弦变换；逆变换同理。因此二维求解的主要工作量为 $O(n_xn_y(\log n_x+\log n_y))$，并且无需构造维数为 $n_xn_y$ 的完整稠密算子矩阵。

例如两个方向各有2个内部点且 $h_x=h_y=1/3$ 时，一维特征值分别为9和27，二维的四个特征值为18、36、36、54。若右端是 $x$ 方向第一正弦模态与 $y$ 方向第二正弦模态的外积，其解只需把这一外积除以36，其他模态没有贡献。

## 266.4 真实离散残量给出的误差保证

设一维数值解为 $\widetilde u$，真实残量 $r=f-A_h\widetilde u$。利用 $S$ 的正交性，

$$
\|\widetilde u-u\|_2\le\frac{\|r\|_2}{\lambda_1}.
$$

因为对任意向量，$A_h^{-1}$ 的谱范数恰为 $1/\lambda_1$。利用 $0\le t\le\pi/2$ 时 $\sin t\ge2t/\pi$，可得 $\lambda_1\ge 4/L^2$；同时 $\lambda_n\le4/h^2$。因此可以给真实解误差提供与物理区间尺度一致的上界，同时看到条件数会随网格加密增大（最小特征值趋近 $\pi^2/L^2$，最大特征值约为 $4/h^2$）。

对于二维问题，若候选 $\widetilde U$ 的真实差分残量是 $R=F-A_x\widetilde U-\widetilde U A_y$，经分别两个正弦变换后 Frobenius 范数不变，并且每个误差频率分量由对应残量分量除以 $\lambda_p+\mu_q$。因此

$$
\|\widetilde U-U\|_F\le
\frac{\|R\|_F}{\lambda_1+\mu_1}.
$$

还可以利用每个频率的独立分母给出更细致的实际误差计算。如果 FFT 或逐频率除法存在舍入误差，完整解应通过原差分公式重新核对残量；只检查频域计算的分母为正不能排除变换中的相位、归一化或指标错误。

## 266.5 连续方程的误差是另一项预算

即使离散残量为零，连续 Poisson 方程的精确解通常也不等于离散解。以一维齐次 Dirichlet 为例，若连续解 $u$ 在闭区间上有四阶连续导数，记 $u_h^\star$ 为它的网格取样。由中心差分 Taylor 余项，

$$
\left|(A_hu_h^\star)_j-(-u''(jh))\right|
\le\frac{h^2}{12}\max_{x\in[0,L]}|u^{(4)}(x)|.
$$

若连续方程为 $-u''=f$，且离散右端为 $f$ 的网格取样，设 $u_h$ 是精确离散解，则它与取样的差由 $A_h^{-1}$ 作用在这一截断误差上。因此

$$
\|\widetilde u-u_h^\star\|_2
\le\frac{\|f_h-A_h\widetilde u\|_2}{\lambda_1}
+\frac{\sqrt n\,h^2}{12\lambda_1}\max|u^{(4)}|.
$$

这里右边第一项是原离散方程求解误差，第二项是离散算子造成的取样误差。使用离散物理尺度的加权范数 $\sqrt h\|\cdot\|_2$ 时，$\sqrt{nh}\le\sqrt L$，在固定区间和足够光滑的连续解下，第二项给出二阶误差界。二维或其他边界条件同样需要根据实际离散格式重新证明截断误差和稳定性关系；一维结论不能直接泛化成所有网格和所有方程的统一精度。

## 习题

<div data-mb-exercise="ch266-ex01">

设区间长度为1、内部点数 $n=3$，所以 $h=1/4$。求一维 Dirichlet 差分矩阵三个特征值的精确表达式，并验证最小特征值下界 $4/L^2$。

</div>

<div data-mb-exercise="ch266-ex02">

设 $n=3$，向量 $x=(1,0,-1)^T$。写出其长度 $2(n+1)$ 的奇延拓数组，用正弦变换公式计算 $S^Tx$，并检验变换前后范数。

</div>

<div data-mb-exercise="ch266-ex03">

在二维矩形网格上，两个方向各有2个内部点且步长为 $1/3$。求二维差分算子的四个特征值；若 $F$ 是两个方向的各自第二个单位正弦模态的外积，写出精确离散解。

</div>

<div data-mb-exercise="ch266-ex04">

一维 Dirichlet 差分方程的物理区间长度为2，数值解的真实离散残量范数为 $10^{-5}$。用仅依赖区间长度的最小特征值下界给出离散解误差上界。这能否认证连续方程取样误差？

</div>

<div data-mb-exercise="ch266-ex05">

设一维区间长度 $L=1$，$h=0.01$，连续齐次 Dirichlet Poisson 解满足 $\max|u^{(4)}|\le100$，离散右端是连续右端的精确取样。数值离散解的物理尺度残量 $\sqrt h\|f_h-A_h\widetilde u\|_2\le10^{-5}$。认证 $\sqrt h\|\widetilde u-u_h^\star\|_2$ 的上界，分别报告求解与离散两项。

</div>

[本章习题解答](SOLUTIONS.md#第二百六十六章)
