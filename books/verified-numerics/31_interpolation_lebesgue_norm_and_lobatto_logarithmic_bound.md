# 第三十一章　多项式插值到底能放大多少数据误差，为什么 Chebyshev 节点使增长仅为对数阶

第二十六章利用 Chebyshev 节点证明解析函数的快速求积；第二十九、三十章讨论了统一范数中的最佳多项式近似。插值与最佳近似并不是同一件事：插值必须经过全部给定样本，样本误差也会随插值传播。本章用 Lebesgue 函数给出数据误差的尖锐放大因子，证明最佳近似与插值误差的关系，并从等距圆周的三角核推导 Chebyshev–Lobatto 节点下一个完全显式的对数级上界。

## 31.1　节点数据怎样进入整个多项式

在 $[-1,1]$ 上取 $N+1$ 个互异实节点 $x_0,\ldots,x_N$，其中 $N\ge1$。定义 Lagrange 基
$$
 \ell_j(x)=\prod_{\substack{0\le k\le N\\k\ne j}}
            \frac{x-x_k}{x_j-x_k}.
 \tag{31.1}
$$
$\ell_j(x_i)=\mathbf1_{\{i=j\}}$，故对任意实数据 $y_0,\ldots,y_N$，唯一次数不超过 $N$ 的插值多项式为
$$
 \mathcal I(y)(x)=\sum_{j=0}^N y_j\ell_j(x).
 \tag{31.2}
$$
唯一性因为两个插值多项式的差若不为零，至多有 $N$ 个不同实根，却要在全部 $N+1$ 个节点处为零。特别地，对常数数据 $y_j=1$ 得 $\sum_j\ell_j(x)=1$。

对数据误差 $e=(e_0,\ldots,e_N)$，插值差为 $\mathcal I(e)$。于是
$$
 |\mathcal I(e)(x)|\le\|e\|_\infty
                \sum_{j=0}^N|\ell_j(x)|.
$$
定义 Lebesgue 函数和 Lebesgue 常数
$$
 \Lambda(x)=\sum_{j=0}^N|\ell_j(x)|,\qquad
 \Lambda_N=\max_{-1\le x\le1}\Lambda(x).
 \tag{31.3}
$$
最大值存在，且 $\Lambda(x)\ge|\sum_j\ell_j(x)|=1$。

**定理 31.1（数据噪声的准确最坏因子）。** 对任意 $\delta\ge0$，
$$
 \sup_{\|e\|_\infty\le\delta}\|\mathcal I(e)\|_\infty
                    =\delta\Lambda_N .
 \tag{31.4}
$$

**证明。** 逐点三角不等式给上界。令 $x_*$ 为 (31.3) 达到最大值处，取 $e_j=\delta\operatorname{sgn}\ell_j(x_*)$（零值时取零）。则 $\|e\|_\infty\le\delta$，且
$\mathcal I(e)(x_*)=\delta\sum_j|\ell_j(x_*)|=\delta\Lambda_N$，达到上界。证毕。

因此 $\Lambda_N$ 不是某种可被任意改善的通用估计，而是在只知道各数据误差的绝对上界、允许误差任意相关时的尖锐因子。若错误有随机结构，可另作统计分析；但若要求给出每组合法误差均成立的确定性证书，不能直接把这个因子替换成均方结果。

对于任意连续$f:[-1,1]\to\mathbb R$，记 $\mathcal I_N f=\mathcal I((f(x_j))_j)$。定理还表明将 $\mathcal I_N$ 看成连续函数统一范数下的线性算子，其范数就是 $\Lambda_N$：上界已证，达到最坏符号的数据可以按节点的实际顺序做分段线性连续插补，在首尾未覆盖区间常值延拓，且绝对值不超过一，故同样达到下界。

## 31.2　插值误差与最佳多项式近似之间的桥梁

设 $E_N(f)=\inf_{\deg p\le N}\|f-p\|_\infty$，它是第29章讨论的统一最佳近似误差。对任意次数不超过 $N$ 的多项式 $p$，$\mathcal I_N p=p$。于是
$$
 f-\mathcal I_N f=(f-p)-\mathcal I_N(f-p).
$$
取统一范数及最小化得

**定理 31.2（Lebesgue 近似不等式）。**
$$
 E_N(f)\le\|f-\mathcal I_N f\|_\infty
                  \le(1+\Lambda_N)E_N(f).
 \tag{31.5}
$$
若实际节点值 $y_j$ 满足 $|y_j-f(x_j)|\le\delta$，则
$$
 \|f-\mathcal I(y)\|_\infty
             \le(1+\Lambda_N)E_N(f)+\delta\Lambda_N .
 \tag{31.6}
$$

**证明。** 左界因插值多项式本身是最佳近似问题的一个候选。右界对上一式使用 $\|\mathcal I_N h\|_\infty\le\Lambda_N\|h\|_\infty$，再对任意 $p$ 取下确界。存在数据误差时，将 $\mathcal I(y)-\mathcal I_Nf$ 用 (31.4) 界住并使用三角不等式即可。证毕。

这给了两种误差的清楚分离：$E_N(f)$ 是有限次数 approximation 本身的限制，$\delta\Lambda_N$ 是数据误差传播。增加节点次数可能降低前者，但若节点配置不佳，也可能使后者被严重放大。

## 31.3　在完整圆周上构造等距节点的三角插值核

考虑 $2N$ 个圆周等距角度 $\theta_k=k\pi/N$，$k=0,\ldots,2N-1$。实三角空间
$$
 \mathcal V_N=\operatorname{span}\{1,\cos\theta,\sin\theta,\ldots,
     \cos((N-1)\theta),\sin((N-1)\theta),\cos(N\theta)\}
$$
维数为 $2N$（$N=1$ 时仅有 $1,\cos\theta$）。定义归一化核
$$
 D_N(t)=\frac{1+2\sum_{k=1}^{N-1}\cos(kt)+\cos(Nt)}{2N}.
 \tag{31.7}
$$
借有限几何级数，或者对普通 Dirichlet 核作平均，可重写为
$$
 D_N(t)=\frac{\sin(Nt)\cot(t/2)}{2N}
             \quad(t\notin2\pi\mathbb Z).
 \tag{31.8}
$$
确实 $1+2\sum_{k=1}^{N-1}\cos kt=\sin((N-1/2)t)/\sin(t/2)$，加上 $\cos Nt$ 后，使用两角差公式得 $\sin Nt\cos(t/2)/\sin(t/2)$。在 $t=0$，定义 (31.7) 给 $D_N(0)=1$。在任意非零网格差 $\theta_i-\theta_j$（模 $2\pi$ 不为零）上，$\sin(N(\theta_i-\theta_j))=0$，因此核为零。

对任意圆周网格数据 $Y_k$，函数
$$
 Q(\theta)=\sum_{k=0}^{2N-1}Y_kD_N(\theta-\theta_k)
 \tag{31.9}
$$
属于 $\mathcal V_N$：低频的移位发生正弦余弦混合但留在空间内，而 $\sin(N\theta_k)=0$ 使最高频移位仍是 $\cos N\theta$ 的倍数。在每个网格点上由核的基性质给 $Q(\theta_j)=Y_j$。由于 $\mathcal V_N$ 维数 $2N$，这种对任意数据存在的插值已经证明取值映射满射、从而双射，给唯一性。

## 31.4　Chebyshev–Lobatto 插值嵌入圆周

现在在 $[-1,1]$ 取 Chebyshev–Lobatto 节点
$$
 x_j=\cos(j\pi/N),\qquad j=0,\ldots,N .
 \tag{31.10}
$$
将节点数据 $y_j$ 扩展为完整圆周的偶数据：
$$
 Y_k=\begin{cases}
 y_k,&0\le k\le N,\\
 y_{2N-k},&N<k<2N.
 \end{cases}
$$
因为数据关于 $\theta\mapsto-\theta$ 对称，$Q(-\theta)$ 插值同一组数据且属于 $\mathcal V_N$；由唯一性，$Q$ 为偶函数。因此 $Q(\theta)$ 是 $1,\cos\theta,\ldots,\cos N\theta$ 的线性组合。借 $T_j(\cos\theta)=\cos j\theta$，得到一个关于 $x=\cos\theta$ 的次数不超过 $N$ 的多项式。它经过原 Lobatto 节点，故恰为 (31.2) 的插值多项式：
$$
 \mathcal I(y)(\cos\theta)
 =\sum_{k=0}^{2N-1}Y_kD_N(\theta-\theta_k).
 \tag{31.11}
$$
由此对任意数据 $\|y\|_\infty\le1$，$|\mathcal I(y)(\cos\theta)|\le\sum_k|D_N(\theta-\theta_k)|$。利用定理31.1的等价算子范数，得到 $\Lambda_N$ 通过圆周核的绝对值总和上界控制。

## 31.5　一个显式的对数上界

**定理 31.3（Lobatto 的对数级数据放大）。** 对 (31.10) 的节点，
$$
 \Lambda_N\le1+\frac2\pi H_{2N-1}
            \le 1+\frac2\pi[1+\log(2N-1)],
 \qquad H_m=\sum_{j=1}^m\frac1j .
 \tag{31.12}
$$

**证明。** 对任意 $\theta$，将其到全部 $2N$ 个等距节点的圆周最短角距离排列为 $0\le d_1\le\cdots\le d_{2N}\le\pi$。令网格间隔 $h=\pi/N$。当 $j\ge2$，有 $d_j\ge(j-1)h/2$：若 $d_j<\pi$，长度 $2d_j$ 的闭圆弧包含至少 $j$ 个网格点，任意相邻的连续网格点沿弧的距离至少 $h$，故弧长至少 $(j-1)h$。若 $d_j=\pi$，此下界同样成立，因为 $(2N-1)h/2<\pi$。

由 (31.7) 的系数绝对值和，$|D_N(t)|\le1$ 对任意 $t$。另一方面若 $d\in(0,\pi]$ 为 $t$ 到 $2\pi\mathbb Z$ 的距离，通过 (31.8)、
$|\sin Nt|\le1$ 和 $0\le\cot(d/2)\le2/d$，得到 $|D_N(t)|\le1/(Nd)$。其中 $\cot(d/2)\le2/d$ 由 $\tan r\ge r$ 在 $0<r<\pi/2$ 成立（导数 $\sec^2 r\ge1$），端点 $r=\pi/2$ 直接取余切零。

所以最接近的一个节点贡献至多一，第 $j\ge2$ 个贡献至多
$$
 \frac1{Nd_j}\le\frac{2}{\pi(j-1)}.
$$
对 $2N$ 个节点求和，再用 (31.11) 的算子范数上界，便得第一式。第二式由 $H_m\le1+\int_1^m ds/s=1+\log m$ 得到。证毕。

该证书并不宣称常数的首项及余项最优，但已经严密证明样本统一误差的最坏放大最多只按 $\log N$ 增长。与 (31.6) 联用，若函数满足第26章 Bernstein 椭圆证书（参数 $\rho>1$、边界模长上界 $M$），Chebyshev 级数截断给
$$
 E_N(f)\le2M\sum_{m>N}\rho^{-m}
        =\frac{2M\rho^{-N}}{\rho-1}.
$$
令 $\widehat\Lambda_N=1+(2/\pi)H_{2N-1}$，得到全区间的可计算插值误差证书
$$
 \|f-\mathcal I(y)\|_\infty
   \le (1+\widehat\Lambda_N)
                  \frac{2M\rho^{-N}}{\rho-1}
                      +\delta\widehat\Lambda_N.
 \tag{31.13}
$$
其中指数下降的是理想多项式截断误差，数据噪声项则由对数因子放大。若噪声项已经占主导，继续增加次数未必改善整体证书。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　两个节点的一次插值。** 取节点 $-1,1$，写出两个 $\ell_j$ 与 Lebesgue 函数，证明 $\Lambda_1=1$。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　三节点的准确 Lebesgue 常数。** 取节点 $-1,0,1$，分区计算 $\Lambda(x)$，并求最大值及取得位置。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　尖锐的有界数据误差。** 对上一题三个节点，若各数据误差绝对值至多 $1/100$，求统一最坏插值误差，并给一组达到它的符号数据。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　圆周核的基性质。** 取 $N=2$，写出 (31.7) 的显式三角式，验证四个网格点上的核值为一、零、零、零。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　理论兼数据证书。** 取 Lobatto 节点 $N=4$，已知 Bernstein 椭圆的 $\rho=2,M=1$ 且数据误差 $\delta=1/100$。使用 (31.13) 给一个完全明确的不超过 $3/5$ 的统一误差上界，说明两个误差项来源。

</div>

[查看本章题解](SOLUTIONS.md#第三十一章)
