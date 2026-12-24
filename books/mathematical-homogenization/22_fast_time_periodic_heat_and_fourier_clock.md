# 第二十二章　材料导率只在快时间中变化，为什么有效导率变成算术平均

一根有细密分层的杆在沿层法线导热时，等效导率往往是调和平均；但若杆在空间上均匀，其导率只在时间中快速、反复切换，每个位置经历相同的冷热变化，那么同样的平均规则未必适用。对空间恒定的扩散张量，所有空间 Fourier 模式各自服从标量衰减方程，快时间的作用可以准确积成一个扩散时钟。这一结构不仅确定有效系数，还能区分正时间的算子误差、光滑初值的统一误差以及初层中不能忽略的高频影响。

## 22.1 时间依赖的热方程

设 $A(s)$ 为一个有界可测、周期为一的实对称 $d\times d$ 张量，存在 $0<m\le M<\infty$ 使几乎处处有 $mI\preceq A(s)\preceq MI$（矩阵序表示二次型大小）。给定 $\varepsilon>0$，在单位周期环面 $\mathbb T^d=(\mathbb R/\mathbb Z)^d$ 上研究
$$
 \partial_t u_\varepsilon=\operatorname{div}_x(A(t/\varepsilon)\nabla_x u_\varepsilon),
 \qquad u_\varepsilon(0,x)=f(x) .
$$
令 $f\in L^2(\mathbb T^d)$，以复指数 $e_k(x)=e^{2\pi i k\cdot x}$ 为标准正交基（$k\in\mathbb Z^d$）。由于张量没有空间变化，每个 $e_k$ 都是任一时刻的空间算子的特征函数，对应非负衰减率 $4\pi^2 k^{\mathsf T}A(t/\varepsilon)k$。

**命题 22.1（逐模态精确时钟）。** 令
$$
 B_\varepsilon(t)=\int_0^t A(s/\varepsilon)\,ds.
$$
则给定初值的演化算子 $S_\varepsilon(t)$ 的 Fourier 系数为
$$
 \widehat{S_\varepsilon(t)f}(k)=
 \exp(-4\pi^2 k^{\mathsf T}B_\varepsilon(t)k)\,\widehat f(k).
 \tag{22.1}
$$
定义平均张量 $\bar A=\int_0^1 A(s)ds$ 以及周期原函数
$$
 P(r)=\int_0^r(A(s)-\bar A)ds,\qquad C=\sup_{r\in[0,1]}\|P(r)\|_{\rm op}.
$$
这里 $r\ge0$，从周期性和零周期积分知 $P(r+1)=P(r)$。扩散时钟满足
$$
 B_\varepsilon(t)=t\bar A+\varepsilon P(t/\varepsilon),\qquad
 \|B_\varepsilon(t)-t\bar A\|_{\rm op}\le C\varepsilon.
 \tag{22.2}
$$
特别地当 $t/\varepsilon$ 为非负整数时，演化算子与平均张量的热演化 $S_0(t)$ 完全一致。

**证明。** 对单个 Fourier 模式，热方程化为绝对连续函数的标量初值问题
$$
 \frac{d}{dt}\widehat u_\varepsilon(t,k)
 =-4\pi^2 k^{\mathsf T}A(t/\varepsilon)k\,\widehat u_\varepsilon(t,k)
$$
几乎处处成立；积分因子立即给出 (22.1)。每项乘子模不超过一，因此对平方可和 Fourier 系数定义出 $L^2$ 压缩算子，由支配收敛知其强连续到 $t=0$。对正时间下界 $t\ge\tau>0$，乘子至少按 $e^{-4\pi^2m|k|^2\tau}$ 衰减，故空间导数级数及几乎处处的时间微分在 $L^2$ 中可逐项处理；这给出热方程的 Fourier 弱解。任何同样初值和弱方程的强连续 $L^2$ 解，其单模态配对满足同一初值问题，因而唯一。对 $B_\varepsilon(t)-t\bar A$ 换元 $r=s/\varepsilon$，得到 (22.2)，在整周期末 $P=0$，此时两组乘子完全相同。

这里 $S_\varepsilon(t)$ 表示从零时刻出发的时间依赖演化，不要求满足时间齐次半群乘法律。平均张量 $\bar A$ 则是常系数，对应真正的热半群。

## 22.2 统一收敛、初值正则性与正时间

定义分数阶 Sobolev 半范数
$$
 |f|_{\dot H^s}^2=\sum_{k\in\mathbb Z^d}(4\pi^2|k|^2)^s|\widehat f(k)|^2\qquad (s>0).
$$
零频项贡献为零，因为两种演化均不改变常数；对 $s=2$，该半范数为 $\|\Delta f\|_2$。

**定理 22.2（快时间扩散的定量平均）。** 对任意 $f\in L^2$ 和 $t>0$，有
$$
 \|(S_\varepsilon(t)-S_0(t))f\|_2
 \le \min\left(1,\frac{C\varepsilon}{\mathrm e m t}\right)\|f\|_2 .
 \tag{22.3}
$$
若 $0<s\le2$ 且 $|f|_{\dot H^s}<\infty$，还有包括 $t=0$ 在内的统一估计
$$
 \sup_{t\ge0}\|(S_\varepsilon(t)-S_0(t))f\|_2
 \le (C\varepsilon)^{s/2}|f|_{\dot H^s}.
 \tag{22.4}
$$
对一般固定的 $L^2$ 初值，左侧也趋于零，但不能从 (22.4) 宣称统一的代数误差率。

**证明。** 对某个 $k$，令 $x=4\pi^2k^{\mathsf T}B_\varepsilon(t)k$、$y=4\pi^2t k^{\mathsf T}\bar A k$。二者均至少为 $mt\lambda_k$，其中 $\lambda_k=4\pi^2|k|^2$，且相差不超过 $C\varepsilon\lambda_k$。由指数函数的中值定理，
$$
 |e^{-x}-e^{-y}|\le C\varepsilon\lambda_k e^{-mt\lambda_k}.
$$
两指数都在 $[0,1]$ 内，故差值也最多为一。利用 $z e^{-z}\le 1/\mathrm e$（$z\ge0$），对所有模态取上界并应用 Parseval 恒等式得 (22.3)。另一方面，上述差值不超过 $\min(1,C\varepsilon\lambda_k)$；对 $0<s\le2$，非负数 $z$ 满足 $\min(1,z)\le z^{s/2}$，所以其平方乘以 $|\widehat f(k)|^2$ 后求和，得到 (22.4)。若 $C=0$，两演化直接由 (22.2) 相同，上式亦成立。一般固定 $f\in L^2$ 时，将 $f$ 写成有限 Fourier 和 $f_R$ 加高频尾，用 (22.4) 控制 $f_R$，用 (22.3) 的平凡上界一控制尾项（对 $t=0$ 差值为零）。先令 $\varepsilon\to0$，再令 Fourier 尾趋零，即得到时间一致的强收敛结论。

## 22.3 初层中的算子误差不必趋于零

对一维例子，令时间导率 $a(r)=1$ 于 $0\le r<1/2$，$a(r)=3$ 于 $1/2\le r<1$，周期延拓。平均导率为二。取 $\varepsilon_j=(4\pi^2 j^2)^{-1}$，$t_j=\varepsilon_j/4$，并以归一化单频 $f_j=e_j$ 为初值。则真实时钟在 $t_j$ 前只经历导率一，平均时钟一直用二，故
$$
 \|(S_{\varepsilon_j}(t_j)-S_0(t_j))f_j\|_2
 =e^{-1/4}-e^{-1/2}>0 .
$$
因此当含零时刻的比较区间固定为 $[0,T]$（任意 $T>0$），算子范数的统一收敛不成立。这个反例的初值随 $\varepsilon_j$ 变化，故不与定理22.2 中每个固定初值的统一强收敛矛盾。

空间均匀、仅时间变化的导率直接取算术平均，是因为 Fourier 模式共同对角化空间算子。若同时存在快速空间振荡，或者所比较的算子不再共享模态，就要处理空间胞问题或者不同时间算子的非交换性。下一章将从有限维耗散矩阵说明，时间平均本身仍可能成立，而整周期精确相同的结论通常不再成立。

## 22.4 习题

<div data-mb-exercise="ch22-ex01">

**22.1** 对本章分段导率一和三的例子，写出 $P(r)$ 在 $[0,1]$ 上的分段公式，求常数 $C$，计算 $t=3\varepsilon/4$ 时的真实时钟和平均时钟。

</div>

<div data-mb-exercise="ch22-ex02">

**22.2** 设一维周期导率 $a(r)=2+\sin(2\pi r)$，求平均、原函数 $P$ 及常数 $C$，并写出初值 $f(x)=\cos(2\pi x)$ 在 $t=\varepsilon/2$ 时的精确解。

</div>

<div data-mb-exercise="ch22-ex03">

**22.3** 若初值 $f\in H^1$，给出包含零时刻的统一误差率；若 $f\in H^2$，再给统一误差率。解释为何常数初值误差恰为零。

</div>

<div data-mb-exercise="ch22-ex04">

**22.4** 验算22.3节反例的两项指数。把复指数初值替换成实归一化余弦 $\sqrt2\cos(2\pi jx)$ 后，误差是否改变？

</div>

<div data-mb-exercise="ch22-ex05">

**22.5** 对任何两个时间 $0\le s\le t$，写出从 $s$ 时刻初值出发的 Fourier 演化乘子，并判断当 $t-s$ 是 $\varepsilon$ 的整数倍但 $s/\varepsilon$ 不是整数时，是否仍与平均热演化精确一致。

</div>

[查看习题解答](SOLUTIONS.md#第二十二章)
