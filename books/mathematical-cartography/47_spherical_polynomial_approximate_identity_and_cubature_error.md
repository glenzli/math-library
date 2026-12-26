# 第四十七章　精确积分多项式为什么足以逼近一般球面函数：正核逼近与求积误差

上一章证明任意球面概率测度都能在给定多项式空间上找到有限正求积规则。有限精确次数只是代数条件，读者自然会关心：如果被积函数不属于多项式空间，例如只是连续函数，那么这些规则是否仍然逐渐精确？本章利用一个显式非负多项式核建立一致逼近，由此把可检验的代数矩精确性转化为一般函数的积分误差界，并说明为什么权重的非负性在这个步骤至关重要。

## 47.1　球面上质量为一的多项式核

设 $\sigma$ 为 $S^2$ 上均匀面积概率测度，即 $\sigma(S^2)=1$。对整数 $M\ge0$，定义

$$
 K_M(x,y)=(M+1)\left(\frac{1+x\cdot y}{2}\right)^M,
 \quad x,y\in S^2 .
 \tag{47.1}
$$

当 $M=0$ 时按常数多项式理解幂零，即 $K_0=1$。由于 $-1\le x\cdot y\le1$，核始终非负；它对 $x,y$ 的各自坐标都是至多 $M$ 次的多项式。

对固定 $x$，利用旋转不变性，以 $x$ 为北极，则 $s=x\cdot y$ 在 $\sigma$ 下均匀分布于 $[-1,1]$。这是第四十章高度坐标的面积公式。写 $u=(1+s)/2$，它在 $[0,1]$ 上均匀分布，故

$$
 \int_{S^2}K_M(x,y)\,d\sigma(y)
       =(M+1)\int_0^1u^M\,du=1 .
 \tag{47.2}
$$

令弦距 $\delta(x,y)=\|x-y\|_2$，则 $\delta^2=2(1-s)=4(1-u)$。同样计算

$$
 \begin{aligned}
 \int_{S^2}\delta(x,y)^2 K_M(x,y)\,d\sigma(y)
 &=4(M+1)\int_0^1(1-u)u^M\,du\\
 &=\frac4{M+2}.
 \end{aligned}
 \tag{47.3}
$$

此二阶矩不依赖中心 $x$，并随 $M$ 增大趋于零。因此 (47.2) 的单位质量越来越集中在 $y=x$ 附近；这种核称为近似恒等核。

## 47.2　把连续函数变成次数可控的多项式

对连续实函数 $f:S^2\to\mathbb R$，定义

$$
 (A_Mf)(x)=\int_{S^2}K_M(x,y)f(y)\,d\sigma(y).
 \tag{47.4}
$$

对固定 $M$，将 (47.1) 展开为关于 $x$ 坐标的有限多项式，每个系数是 $y$ 的多项式同 $f(y)$ 乘积的积分。因此 $A_Mf\in\mathcal P_M$。同时由非负性和 (47.2)，$A_M1=1$，若 $f\ge0$ 则 $A_Mf\ge0$，且

$$
 \|A_Mf\|_\infty\le\|f\|_\infty .
$$

定义 $f$ 关于弦距的一致连续模

$$
 \omega_f(\eta)=
 \sup\{|f(x)-f(y)|:x,y\in S^2,\ \|x-y\|\le\eta\},
 \quad 0<\eta\le2.
$$

**定理 47.1（显式球面多项式一致逼近）。** 对所有连续 $f$ 和 $0<\eta\le2$，

$$
 \|A_M f-f\|_\infty
   \le\omega_f(\eta)
         +\frac{8\|f\|_\infty}{(M+2)\eta^2}.
 \tag{47.5}
$$

特别 $\|A_M f-f\|_\infty\to0$，即球面多项式在连续函数空间上一致稠密。

**证明。** 用 $A_M1=1$ 将误差写成

$$
 |A_Mf(x)-f(x)|
   \le\int_{S^2}|f(y)-f(x)|K_M(x,y)\,d\sigma(y).
$$

在 $\delta(x,y)\le\eta$ 的区域，被积差值至多 $\omega_f(\eta)$，该区域核质量不超过一。在其补集，差值至多 $2\|f\|_\infty$，且 $\mathbf 1_{\{\delta>\eta\}}\le\delta^2/\eta^2$，故由 (47.3) 知其核质量不超过 $4/((M+2)\eta^2)$。相加并取关于 $x$ 的上确界得到 (47.5)。先取 $\eta$ 小使连续模小，再对固定 $\eta$ 令 $M\to\infty$，即得一致收敛。证毕。

这个证明同时给出构造性逼近算子和误差尺度，无需引用一般的多项式逼近定理。应注意它仅给一个显式且方便验证的近似序列，并未断言 $A_Mf$ 是次数 $M$ 的最佳一致近似。

## 47.3　具有 Hölder 正则性的函数有直接速率

若 $0<\beta\le1$ 且存在 $L\ge0$，使

$$
 |f(x)-f(y)|\le L\delta(x,y)^\beta
                  \qquad(x,y\in S^2),
 \tag{47.6}
$$

则称 $f$ 关于弦距有 Hölder 指数 $\beta$ 及常数 $L$，$\beta=1$ 时即 Lipschitz 条件。对固定 $x$，$K_M(x,y)d\sigma(y)$ 是概率测度。由 $s^{\beta/2}$ 在 $s\ge0$ 上凹及 Jensen 不等式，

$$
 \begin{aligned}
 |A_Mf(x)-f(x)|
 &\le L\int \delta(x,y)^\beta K_M(x,y)\,d\sigma(y)\\
 &\le L\left(\int \delta(x,y)^2 K_M(x,y)\,d\sigma(y)\right)^{\beta/2}.
 \end{aligned}
$$

故有

$$
 \|A_M f-f\|_\infty\le
       L\left(\frac4{M+2}\right)^{\beta/2}.
 \tag{47.7}
$$

特别 Lipschitz 函数的误差不超过 $2L/\sqrt{M+2}$。这个速率来自该核的二阶集中尺度，可能比使用更强逼近核所得的最优阶弱。弦距与球面最短弧距 $\theta$ 满足 $\delta=2\sin(\theta/2)\le\theta\le(\pi/2)\delta$，所以若用户给出的是弧距 Hölder 常数 $L_{\rm arc}$，仍可用 (47.7)，但需换为弦距常数 $L\le(\pi/2)^\beta L_{\rm arc}$。

## 47.4　正求积与最佳一致逼近之间的误差传递

现在令 $\mu$ 是任意球面 Borel 概率测度（可以不是 $\sigma$），且有限求积规则

$$
 Q_t f=\sum_{i=1}^{N_t}w_i f(x_i),\qquad w_i>0,\quad\sum_iw_i=1
$$

对 $\mathcal P_t$ 精确积分 $\mu$。给定任意连续函数 $f$ 和任意 $p\in\mathcal P_t$，由精确性，积分误差等于

$$
 Q_t f-\int f\,d\mu
   =Q_t(f-p)-\int(f-p)\,d\mu .
$$

两个线性泛函均由概率测度给出，其关于一致范数的算子范数均为一。因此

$$
 \left|Q_t f-\int f\,d\mu\right|
     \le2\|f-p\|_\infty .
$$

**定理 47.2（正求积误差界）。** 在上述假设下，定义最佳逼近误差
$E_t(f)=\inf_{p\in\mathcal P_t}\|f-p\|_\infty$，则

$$
 \left|Q_t f-\int f\,d\mu\right|\le2E_t(f)
                                         \le2\|f-A_t f\|_\infty.
 \tag{47.8}
$$

因此对任意 $t\to\infty$ 的正精确规则族，无论节点如何变化，其求积都对每个固定连续 $f$ 收敛到 $\mu$ 的积分。在 (47.6) 下还得到统一显式界

$$
 \left|Q_t f-\int f\,d\mu\right|
       \le2L\left(\frac4{t+2}\right)^{\beta/2}.
 \tag{47.9}
$$

**证明。** 上述估计对每个 $p$ 都成立，取下确界得到 (47.8) 的首个不等式，再取 $p=A_t f\in\mathcal P_t$ 得第二个。收敛由定理47.1 给出，定量界则由 (47.7) 得到。证毕。

换言之，用有限求积定义概率测度 $\nu_t=\sum_iw_i\delta_{x_i}$，则当 $t\to\infty$ 时，$\nu_t$ 弱收敛到 $\mu$（这里弱收敛指对每个连续函数的积分收敛），甚至对给定常数 $L$、指数 $\beta$ 的整个 Hölder 函数族有同一积分误差上界。逼近核使用 $\sigma$ 只是为了构造球面上的多项式，定理的目标积分仍然是任意 $\mu$。

如果允许实权重有负数，则从精确性只可推出

$$
 \left|Q_t f-\int f\,d\mu\right|
       \le(1+\sum_i|w_i|)E_t(f).
 \tag{47.10}
$$

此时若总绝对权重有统一上界仍能得连续函数收敛。但仅有精确次数增长、没有控制这个范数，不能再用原来的无条件误差论证。这说明正性不是外观上的附加限制，而是保证误差不会因权重抵消而任意放大的结构性质。

## 47.5　显式核对一次函数的缩减

为理解 $A_M$ 和精确投影的区别，考虑 $f(y)=b\cdot y$，其中 $b\in\mathbb R^3$ 固定。对于给定 $x$，向量

$$
 v_M(x)=\int y K_M(x,y)\,d\sigma(y)
$$

在全部保持 $x$ 的旋转下不变，所以平行于 $x$。其沿 $x$ 的分量为

$$
 \begin{aligned}
 x\cdot v_M(x)
 &=(M+1)\int_0^1(2u-1)u^M\,du\\
 &=\frac{2(M+1)}{M+2}-1=\frac{M}{M+2}.
 \end{aligned}
$$

于是

$$
 A_M f=\frac{M}{M+2}f.
 \tag{47.11}
$$

即使 $M\ge1$ 使 $f\in\mathcal P_M$，近似核也没有严格保持该函数。不过误差精确为 $2\|b\|_2/(M+2)$，比单用 Lipschitz 上界的 $2\|b\|_2/\sqrt{M+2}$ 更小。另一方面，任何对 $\mathcal P_M$ 精确的求积，直接积分这个一次函数时误差为零。故不能把逼近算子和目标求积的精确性混为一谈；$E_M(f)$ 在此为零，但选择的某个近似多项式未必实现这个最优值。

**小结。** 球面高度均匀分布提供显式非负多项式核，其质量为一且弦距二阶矩为 $4/(M+2)$。核逼近将连续函数一致变为多项式，正求积则通过概率权重把逼近误差稳定地传递为积分误差。于是多项式精确次数不再只是矩表中的代数指标，而有可证明的一般函数逼近意义。

## 习题

<div data-mb-exercise="ch47-ex01">

证明核 $K_M$ 在半径 $0\le r\le2$ 的弦距球外的质量恰为 $(1-r^2/4)^{M+1}$，并比较 (47.5) 使用的二阶矩粗界。

</div>

<div data-mb-exercise="ch47-ex02">

若 $f$ 关于弦距具有 Hölder 指数 $1/2$ 及常数 $L=3$，在精确次数 $t=62$ 的任意正求积规则上，计算 (47.9) 的误差上界。

</div>

<div data-mb-exercise="ch47-ex03">

由核的旋转对称性，证明 $\int K_M(x,y)\,d\sigma(x)=1$。进而证明 $\int A_M f\,d\sigma=\int f\,d\sigma$，解释这与 (47.11) 对一次函数的缩减为何并不冲突。

</div>

<div data-mb-exercise="ch47-ex04">

设一族实权求积 $Q_t$ 对 $\mathcal P_t$ 精确且 $\sum_i|w_i|\le C$ 对所有 $t$ 成立。证明其对每个连续球面函数收敛；若 $f$ 关于弦距是 $L$-Lipschitz 的，写出误差上界。

</div>

<div data-mb-exercise="ch47-ex05">

取 $f(y)=y_3$，计算 $A_3 f$ 及其一致误差。若 $Q_3$ 是任意对 $\mathcal P_3$ 精确的求积规则，求其直接积分 $f$ 时的误差。解释二者的区别。

</div>
