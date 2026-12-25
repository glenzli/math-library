# 第二十六章　普通区间没有周期接缝，怎样仍然利用复解析性认证快速求积

上一章在周期函数上证明：若有关于复条带的模长证书，等距周期求积的误差随点数指数下降。而普通有限区间上的解析函数一般不能简单地首尾相接。Clenshaw–Curtis 求积使用 Chebyshev 点，它先把区间函数改写为角度的偶周期函数，再在角度空间插值，最后对原区间的插值多项式精确积分。本章要同时证明节点、权重和解析余项的性质，进而将它们用于可靠积分区间。

## 26.1　从复椭圆到 Fourier 系数界

参考积分区间为 $[-1,1]$。参数 $\rho>1$ 的 Bernstein 椭圆是
$$
 \Gamma_\rho=\left\{\frac12(w+w^{-1}):|w|=\rho\right\}.
 \tag{26.1}
$$
长、短半轴分别为 $(\rho+\rho^{-1})/2$ 与 $(\rho-\rho^{-1})/2$。设 $f$ 在包含该闭椭圆内部和边界的开邻域全纯，实轴上取实值，且 $|f(z)|\le M$ 对所有 $z\in\Gamma_\rho$ 成立。

记 Chebyshev 多项式 $T_m(\cos\theta)=\cos(m\theta)$，角度函数 $F(\theta)=f(\cos\theta)$。因为 $\cos z=(e^{iz}+e^{-iz})/2$，$F$ 在包含 $|\operatorname{Im}z|\le\log\rho$ 的开邻域全纯且为 $2\pi$ 周期偶函数；上下两条水平边的余弦像均是 $\Gamma_\rho$。

**定理 26.1（Chebyshev 系数的椭圆界）。** 在上述条件下，$f$ 具有在 $[-1,1]$ 一致且绝对收敛的级数
$$
 f(x)=\sum_{m=0}^\infty a_m T_m(x),\qquad
 |a_0|\le M,\quad |a_m|\le 2M\rho^{-m}\quad(m\ge1).
 \tag{26.2}
$$

**证明。** 对角度函数 $F$ 使用定理25.2的 Fourier 系数推导，得到 $|c_k|\le M\rho^{-|k|}$ 对非零整数 $k$ 成立；零频率从同样的水平平移积分得到 $|c_0|\le M$。偶性给 $c_{-k}=c_k$，因此 $F=c_0+2\sum_{k\ge1}c_k\cos(k\theta)$，级数绝对一致收敛。令 $a_0=c_0,a_m=2c_m$，用 $x=\cos\theta$ 覆盖全区间即得 (26.2)。$\square$

椭圆的选择需要验证全纯性。例如 $f(z)=1/(A-z)$、$A>1$ 时，若椭圆的长半轴 $d=(\rho+\rho^{-1})/2<A$，那么 $|A-z|\ge A-\operatorname{Re}z\ge A-d$，整个闭椭圆内部不包含极点，边界模长至多 $(A-d)^{-1}$。不能仅因为实区间无零分母，就断言任意 $\rho$ 都可用。

## 26.2　角度网格的多项式混叠与离散余弦变换

取 $N\ge1$ 和 Chebyshev–Lobatto 节点
$$
 x_j=\cos(j\pi/N),\quad 0\le j\le N .
$$
用 $\mathcal I_N f$ 表示经过这些相异节点的唯一次数不超过 $N$ 的插值多项式。这里有 $N+1$ 个函数值；相邻节点在 $x$ 空间并不等距。定义求积函数
$$
 C_N(f)=\int_{-1}^1 \mathcal I_N f(x)\,dx.
 \tag{26.3}
$$

若整数 $m\ge0$，令其模 $2N$ 的余数为 $r\in\{0,\ldots,2N-1\}$，定义折叠次数 $m_*=\min(r,2N-r)$。在所有节点有 $\cos(mj\pi/N)=\cos(m_*j\pi/N)$，故
$$
 \mathcal I_N T_m=T_{m_*}.
 \tag{26.4}
$$
这说明角度高频在有限插值空间中被折叠为低频，而不是全部丢弃。

为了直接求权重，令 $\eta_0=\eta_N=1/2$，其它 $\eta_j=1$。记 $\theta_j=j\pi/N$。

**引理 26.2（端点半权的离散正交）。** 对 $0\le k,\ell\le N$，
$$
 \sum_{j=0}^N \eta_j\cos(k\theta_j)\cos(\ell\theta_j)=
 \begin{cases}N/(2\eta_k),&k=\ell,\\0,&k\ne\ell.\end{cases}
 \tag{26.5}
$$

**证明。** 对整数 $h$，将 $\sum_{j=0}^{N}\eta_j\cos(h\theta_j)$ 乘以二，等于完整 $2N$ 点周期网格上 $\cos(hj\pi/N)$ 的和，因为内部角度与其反射角度的余弦相同。故该半权和在 $h$ 为 $2N$ 整数倍时为 $N$，其余为零。再用 $\cos k\theta\cos\ell\theta=[\cos((k-\ell)\theta)+\cos((k+\ell)\theta)]/2$。若 $k\ne\ell$，两个频率均非 $2N$ 整数倍，得零；若 $k=\ell$，差频为零，和频仅在 $k=0,N$ 时也属于整倍数，从而分别给端点权与内点权之式。$\square$

因此插值多项式可写成
$$
 \mathcal I_N f(x)=\sum_{k=0}^N\eta_k d_k T_k(x),\qquad
 d_k=\frac2N \sum_{j=0}^N\eta_j f(x_j)\cos(k\theta_j).
 \tag{26.6}
$$
事实上在节点空间有 $N+1$ 个互相正交的非零余弦向量，应用 (26.5) 求展开系数即得到 (26.6)。定义
$$
 J_k=\int_{-1}^1T_k(x)dx=
 \begin{cases}
 2/(1-k^2),& k\ \text{为偶数},\\
 0,& k\ \text{为奇数}.
 \end{cases}
 \tag{26.7}
$$
用 $x=\cos\theta$ 得 $\int_0^\pi\cos(k\theta)\sin\theta d\theta$，积化和差后立即得到上述偶数公式；奇数时关于 $\pi/2$ 反射换号，因此积分为零。特别是 $J_0=2$。代入 (26.6)，求积可以写为
$$
 C_N(f)=\sum_{j=0}^N w_j f(x_j),\qquad
 w_j=\frac{2\eta_j}N\sum_{k=0}^N\eta_k J_k\cos(k\theta_j).
 \tag{26.8}
$$

## 26.3　权重严格为正，解析余项于是可认证

**定理 26.3（Clenshaw–Curtis 正权）。** (26.8) 的全部权重严格为正，并且 $\sum_{j=0}^N w_j=2$。求积对所有次数至多 $N$ 的多项式精确。

**证明。** 根据定义 (26.3)，次数至多 $N$ 的多项式经插值后不变，故求积精确；对常数 $1$ 测试即得权重和二。利用 (26.7)，权重中余弦和的 $k=0$ 项为 $\eta_0J_0=1$，其余只有偶数 $k=2m$ 可能非零。用 $\eta_k\le1$ 和 $\cos(k\theta_j)\le1$，对 $K=\lfloor N/2\rfloor$ 有
$$
 \begin{aligned}
 \sum_{k=0}^N\eta_kJ_k\cos(k\theta_j)
 &\ge1-\sum_{m=1}^{K}\frac{2}{4m^2-1}\\
 &=1-\sum_{m=1}^{K}\left(\frac1{2m-1}-\frac1{2m+1}\right)
 =\frac1{2K+1}>0 .
 \end{aligned}
$$
再乘 $2\eta_j/N>0$，得到所述严格正性。$\square$

**定理 26.4（复椭圆积分误差界）。** 在第26.1节的全纯和模长条件下，
$$
 \left|\int_{-1}^1f(x)\,dx-C_N(f)\right|
          \le \frac{8M\rho^{-N}}{\rho-1}.
 \tag{26.9}
$$

**证明。** 取 (26.2) 的前 $N+1$ 项 $P_N=\sum_{m=0}^N a_mT_m$，则 $|T_m(x)|\le1$ 在实区间上，故
$$
 \|f-P_N\|_\infty\le2M\sum_{m=N+1}^\infty\rho^{-m}
                 =\frac{2M\rho^{-N}}{\rho-1}.
$$
由定理26.3，阶 $N$ 的求积精确积分 $P_N$，且因权重正、和二，对任何余项 $v$ 具有 $|C_N(v)|\le2\|v\|_\infty$。真实积分同样满足该界。将 $v=f-P_N$ 代入两项并用三角不等式，即得 (26.9)。$\square$

亦可利用 (26.4) 给误差的精确系数展开 $\sum_{m>N}a_m(J_m-J_{m_*})$；定理26.4只用统一模长证书，不依赖它们的符号或额外抵消。对奇数 Chebyshev 模态，折叠次数仍为奇数，因而两个积分同时为零，这类结构可在特定问题中给出更小误差。

## 26.4　从精确权重转向机器可核对的积分包围

理论节点和权重都是精确实数，实际计算需给它们区间包围。假设已通过带外向舍入的三角函数、算术运算算出 $x_j$ 的区间以及 (26.8) 的权重区间 $W_j$；再用函数定义给出在该节点区间上的值区间 $F_j$，使 $f(x_j)\in F_j$。可以利用定理26.3将 $W_j$ 与 $[0,2]$ 取交。真实积分满足
$$
 \int_{-1}^1 f\in
    \left(\sum_{j=0}^N W_j F_j\right)+[-E_N,E_N],
 \qquad E_N=\frac{8M\rho^{-N}}{\rho-1}.
 \tag{26.10}
$$
点位舍入已由 $F_j$ 吸收，权重舍入已由 $W_j$ 吸收，几何尾界则由 $E_N$ 吸收。如果目标是 $[c,d]$ 上的积分（$c<d$），用 $t=(c+d)/2+(d-c)x/2$ 将被积函数变成 $x$ 的函数，最后将证书乘以 $(d-c)/2$。对于复奇点很靠近实区间的函数，$\rho$ 只能略大于一，指数界可能比低阶分段求积更昂贵；验证方法可以比较两种证书的所需节点成本，而不能只根据理论收敛阶判断实际性能。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　合法的复椭圆。** 对 $f(x)=1/(2-x)$ 选择 $\rho=2$，证明合法，求边界模长充分界 $M$，写出 $N=10$ 的 (26.9) 数值有理误差上界。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　三节点恢复 Simpson 公式。** 取 $N=2$，用 (26.8) 算出 $w_0,w_1,w_2$，并对 $f(x)=x^4$ 求其求积的真实误差。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　四节点上同一高频的折叠。** 对 $N=3,m=11$ 和 $m=8$，分别求 $m_*$、$C_N(T_m)$ 与真实积分 $J_m$，判断误差。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　浮点数据的读数误差如何传播。** 若 $x_j,w_j$ 确切，节点读数误差都不超过 $\epsilon>0$，求由数据误差引起的最大求积误差；与解析离散化误差 (26.9) 合并，并说明为什么总界不需要额外乘 $N+1$。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　奇数阶多项式的额外精确性。** 证明当 $N$ 为偶数时，Clenshaw–Curtis 求积对次数 $N+1$ 的所有多项式也精确；并证明对偶次 $N+2$ 的 $T_{N+2}$ 不精确。

</div>

[查看本章题解](SOLUTIONS.md#第二十六章)
