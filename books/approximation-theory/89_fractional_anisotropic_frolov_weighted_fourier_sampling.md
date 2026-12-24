# 第八十九章 分数阶各向异性混合光滑性与 Frolov 加权 Fourier 取样

第86章借助各个整数混合导数的离散 Bessel 界得到 Frolov 求积误差。然而实际函数的光滑性可以是非整数，也可以在各坐标上不同。本章绕过整数微分，直接在 Fourier 权重下证明固定支撑函数的加权频率取样界，再通过各向异性双曲分层，辨明最小光滑指数及达到该指数的坐标数分别如何控制代数及对数误差。

## 89.1 分数阶混合 Fourier 权重

固定维数 $d$，令 $\boldsymbol r=(r_1,\ldots,r_d)$，其中每个 $r_i>1/2$ 为实数。定义

$$
w_{\boldsymbol r}(\xi)=\prod_{i=1}^d(1+|2\pi\xi_i|^2)^{r_i},\qquad
\|f\|_{\boldsymbol r}^2=\int_{\mathbb R^d} w_{\boldsymbol r}(\xi)|\widehat f(\xi)|^2d\xi .
$$

对 $f\in C_c^\infty((0,1)^d)$ 采用零延拓及第85章的 Fourier 变换。记 $\mathcal H_{\boldsymbol r,0}$ 为这些函数在所定义范数下的完备化。其元素可以看作零延拓的 $L^2$ 函数（加权 Fourier 乘子至少为一），并且

$$
\|\widehat f\|_1\le
\left(\int_{\mathbb R^d}w_{\boldsymbol r}(\xi)^{-1}d\xi\right)^{1/2}\|f\|_{\boldsymbol r}.
$$

由于 $r_i>1/2$，各一维倒权重积分皆有限，故右侧常数有限。Fourier 反演给连续代表以及 $\|f\|_\infty\le C_{\boldsymbol r,d}\|f\|_{\boldsymbol r}$，同样延拓至完备化；其连续代表仍支撑于 $[0,1]^d$。这说明点取值及有限点求积在所定义空间上良定义。当 $r_i$ 是整数时，相应权重也可展开成有限混合导数平方和（按二项式系数加权），与第86章范数等价。对一般分数阶，本章不借用这样的有限导数表达。

## 89.2 固定支撑的加权频率样本

**定理（分数阶加权 Bessel 型界）。** 设 $\Lambda\subset\mathbb R^d$ 是任意可数的最大范数1分离集，即不同 $\lambda,\lambda'$ 满足 $\|\lambda-\lambda'\|_\infty\ge1$。则对任意 $f\in\mathcal H_{\boldsymbol r,0}$，

$$
\sum_{\lambda\in\Lambda}w_{\boldsymbol r}(\lambda)|\widehat f(\lambda)|^2
\le C_{\boldsymbol r,d}\|f\|_{\boldsymbol r}^2.
$$

**证明。** 先对紧支撑光滑函数。令 $v=w_{\boldsymbol r}^{1/2}$，利用

$$
1+|2\pi(a+b)|^2\le2(1+|2\pi a|^2)(1+|2\pi b|^2)
$$

逐坐标相乘并按 $r_i/2$ 取幂，得到

$$
v(\lambda)\le 2^{(\sum_i r_i)/2}v(\xi)v(\lambda-\xi).
$$

取固定 $\chi\in C_c^\infty(\mathbb R^d)$，在 $[0,1]^d$ 上恒为一。于是 $f=\chi f$，$\widehat f(\lambda)=\int\widehat\chi(\lambda-\xi)\widehat f(\xi)d\xi$。令

$$
K(z)=2^{(\sum_i r_i)/2}v(z)|\widehat\chi(z)|,\qquad a(\xi)=v(\xi)|\widehat f(\xi)|.
$$

因 $\widehat\chi$ 快速衰减，$K(z)$ 非负且对任意固定 $M$ 皆有 $K(z)\le C_M(1+\|z\|_\infty)^{-M}$。由权重不等式，

$$
v(\lambda)|\widehat f(\lambda)|\le\int K(\lambda-\xi)a(\xi)d\xi .
$$

对该积分用以 $K(\lambda-\xi)d\xi$ 为权的 Cauchy–Schwarz，得

$$
w_{\boldsymbol r}(\lambda)|\widehat f(\lambda)|^2
\le\|K\|_1\int K(\lambda-\xi)|a(\xi)|^2d\xi .
$$

关键是 $\sup_\xi\sum_{\lambda\in\Lambda}K(\lambda-\xi)$ 有限且与 $\Lambda$ 无关。确实，以 $\xi$ 为中心、半径 $j+1$ 的最大范数盒内至多 $(2j+3)^d$ 个分离点，可将各点中心边长1的不交开小盒的体积与扩展盒比较。按整数距离 $j$ 分层，取 $M>d+1$，快速衰减给出统一可和上界。故对频率点求和、用 Tonelli 交换并代入该界，得到

$$
\sum_\lambda w_{\boldsymbol r}(\lambda)|\widehat f(\lambda)|^2\le
\|K\|_1\left(\sup_\xi\sum_\lambda K(\lambda-\xi)\right)
\int |a(\xi)|^2d\xi .
$$

即为结论。通过完备化，光滑近似在 $L^2$ 中收敛且具有固定支撑，因此也在 $L^1$ 中收敛，从而其 Fourier 变换逐点（实际一致）收敛。对频率和用 Fatou 即将界延拓至 $\mathcal H_{\boldsymbol r,0}$。这直接证明了分数阶加权取样，不涉及将分数阶导数当作局部支撑函数。

## 89.3 各向异性的双曲层级计数

取第85章容许矩阵 $A$，$T=N^{1/d}A,N\ge1$，对偶格为 $T\mathbb Z^d$。由坐标乘积下界，它是最大范数1分离集。设

$$
r_*=\min_i r_i,\qquad
\nu=\#\{i:r_i=r_*\},\qquad \nu\ge1.
$$

沿用第86章的二进分层：坐标层 $s_i=0$ 对应 $|\xi_i|<1$，$s_i\ge1$ 对应 $2^{s_i-1}\le|\xi_i|<2^{s_i}$。设 $\ell=\sum_i s_i$，则该块非零对偶格点只有在 $2^\ell\ge N$ 时才可能出现，且块内格点数至多 $C_d 2^\ell/N$。同时

$$
w_{\boldsymbol r}(\xi)^{-1}\le C_{\boldsymbol r,d}2^{-2\sum_i r_i s_i}.
$$

**引理（临界坐标计数）。** 对 $\ell\ge0$，

$$
\sum_{\substack{s\in\mathbb N_0^d\\\sum_i s_i=\ell}}
2^{-2\sum_i(r_i-r_*)s_i}\le C_{\boldsymbol r,d}(1+\ell)^{\nu-1}.
$$

**证明。** 先固定非临界坐标的层级向量 $t$（对应 $r_i>r_*$），其总和为 $|t|_1\le\ell$。剩余临界坐标总层级为 $\ell-|t|_1$，可能数为 $\binom{\ell-|t|_1+\nu-1}{\nu-1}\le C_d(1+\ell)^{\nu-1}$。在限制外延拓对所有非临界层级求和，

$$
\sum_t 2^{-2\sum_{i:r_i>r_*}(r_i-r_*)t_i}
=\prod_{i:r_i>r_*}(1-2^{-2(r_i-r_*)})^{-1}<\infty.
$$

与上述可能数相乘即得结论。若所有坐标临界，空乘积为一，恢复通常的各向同性层级计数。

于是令 $L=\lceil\log_2 N\rceil$，得到

$$
\begin{aligned}
\sum_{\lambda\in T\mathbb Z^d\setminus\{0\}} w_{\boldsymbol r}(\lambda)^{-1}
&\le\frac{C_{\boldsymbol r,d}}N
\sum_{\ell\ge L}(1+\ell)^{\nu-1}2^{-(2r_*-1)\ell}\\
&\le C'_{\boldsymbol r,d}N^{-2r_*}(1+\log N)^{\nu-1}.
\end{aligned}
$$

最后一步使用 $2r_*-1>0$ 和 $\sum_{j\ge0}(1+j)^{\nu-1}2^{-(2r_*-1)j}<\infty$。常数可能随非临界指数趋近 $r_*$ 而增大，不能认为改变临界坐标数时有统一连续的常数。

## 89.4 分数阶各向异性确定性求积率

**定理（确定性 Frolov 上界）。** 对任意 $f\in\mathcal H_{\boldsymbol r,0}$，第85章的 Frolov 规则及其任意整体平移具有误差界

$$
|Q_N(f)-I(f)|\le
C_{\boldsymbol r,d}N^{-r_*}(1+\log N)^{(\nu-1)/2}\|f\|_{\boldsymbol r}.
$$

**证明。** 先对紧支撑光滑函数，Poisson 求和将误差写成对偶非零频率的 Fourier 和（平移时每项乘单位模相位）。Cauchy–Schwarz 给

$$
|Q_N(f)-I(f)|\le
\left(\sum_{\lambda\ne0} w_{\boldsymbol r}(\lambda)^{-1}\right)^{1/2}
\left(\sum_{\lambda\ne0}w_{\boldsymbol r}(\lambda)|\widehat f(\lambda)|^2\right)^{1/2}.
$$

第一因子用第89.3节倒权重估计，第二因子用第89.2节分数阶加权取样界，即得所述结论。任意平移的节点数仍统一为 $O(N)$，每个点权重 $O(1/N)$，故规则对一致范数有统一连续性。再利用第89.1节完备化的连续代表，一致收敛的稠密近似允许将估计延拓至全空间。

给定真实节点预算 $n$，用第85章的固定比例缩放 $N\asymp n$，得到同一关于 $n$ 的误差率。当恰好一个坐标具有最小光滑性时 $\nu=1$，上界没有对数损失；当多个坐标同为最弱方向，对数指数正由这些方向的个数控制。下一章进一步求随机规则的最优指数及分数阶点值算法下界。

## 习题

<div data-mb-exercise="ch89-ex01">

证明 $w_{\boldsymbol r}^{-1}$ 可积当且仅当每个 $r_i>1/2$（只讨论 $r_i>0$）。说明这为什么是上述 Fourier 反演控制点取值的自然条件。

</div>
<div data-mb-exercise="ch89-ex02">

详细证明权重的乘法比较式以及分离频率集上 $\sup_\xi\sum_{\lambda\in\Lambda}K(\lambda-\xi)<\infty$，其中 $K$ 为第89.2节的快速衰减核。

</div>
<div data-mb-exercise="ch89-ex03">

对 $d=3,\boldsymbol r=(1,3/2,1)$，写出临界坐标计数的具体上界及最终确定性 Frolov 误差率。

</div>
<div data-mb-exercise="ch89-ex04">

对 $d=2,\boldsymbol r=(3/4,5/4)$，计算第89.3节分层尾和的阶数，并说明此情形的确定性 Frolov 上界为什么没有对数因子。

</div>
<div data-mb-exercise="ch89-ex05">

在每个 $r_i$ 都为正整数时，将 $\|f\|_{\boldsymbol r}^2$ 按 Plancherel 展开为含全部混合导数的加权平方和，并解释第89.2节的证明为何不再依赖这一整数表达。

</div>

[本章习题解答](SOLUTIONS.md#第八十九章)
